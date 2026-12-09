# `[Preliminary Work]` `verified-sf-silmarils`: A Preliminary Analysis of `SILMARILS` (`arXiv:2605.03230v2`) and a Candidate Masked-Shamir Repair (`SF-SILMARILS`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, threat-model interpretations, and benchmark figures may contain errors; the C11 baselines are our own standalone reimplementation of the original scheme rather than executions of the original authors' Rust crate, and the Lean 4.31.0 proofs check simplified algebraic and arithmetic lemmas rather than the full cryptographic protocol. Corrections and feedback from the original authors and the community are welcome via GitHub issues.

> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> - **Preliminary Work Status**: This repository and its companion manuscript (`paper/main.pdf`, *"[Preliminary Work] A Preliminary Analysis of SILMARILS: Potential Issues and a Candidate Repair"*) constitute an **unrefereed preliminary working draft** (December 2026, revised following an internal second review), provided strictly `"AS IS"` without warranty of any kind for academic discussion.
> - **Original Authors' Rights**: All intellectual property, credit, and rights for the analyzed scheme and reference repository — **`SILMARILS`** (*"SILMARILS: Information-Theoretic and Quantum-Secure Designated-Verifier Signatures"*, `arXiv:2605.03230v2`, by Hassan Khodaiemehr, Khadijeh Bagheri, Chen Feng, and Dariia Porechna, and official two-party Rust reference `https://github.com/eternax-ai/silmarils-paper`) — belong exclusively to their original authors.
> - **Author & Affiliation**: **Hao Xu** (`hxu@tongji.edu.cn`), College of Electronic and Information Engineering, Tongji University, Shanghai, China.

---

## 1. Overview

`SILMARILS` (`arXiv:2605.03230v2` and `eternax-ai/silmarils-paper`) investigates lightweight authentication over $\mathbb{F}_p$ using $2$-out-of-$2$ Shamir secret sharing ($\mathsf{SSS}_{2,2}$) in two distinct settings:
1. A **two-party transferable designated-verifier (TDV)** mode (Algorithms 1–3, Section 4.2, and `src/signature.rs`), where a signer and designated verifier share a pairwise TLS-derived channel key $k_{\mathrm{sig}}$ and verify five-element signatures ($\sigma_1, \dots, \sigma_5$) against $r = H(M, \mathrm{HMAC}_{k_{\mathrm{sig}}}(M))$.
2. A **paper-only three-party broadcast information-checking (IC)** mode (Algorithms 4–8, Section 4.1, and Theorem 8), where $\mathcal{P}_1$ hashes $(M, \sigma_{\mathrm{alg}})$ into an affine IC protocol based on Protocol 18.7 of Tyagi and Watanabe (*Information-Theoretic Cryptography*, 2023).

Following a second review of our initial December 2026 draft against the primary LaTeX source and official Rust crate, this repository separates **three confirmed specification and proof issues** from **five narrowed API, algebraic, or pseudocode observations** and **one withdrawn claim**, and presents **`SF-SILMARILS`** as a candidate $64\,\mathrm{B}$ masked-Shamir and salted-digest repair.

---

## 2. Claim Status After Second Review

| Claim | Status after second review | True scope |
| :--- | :--- | :--- |
| **`ATK-1a`** (Pre-release receipt extraction in 2P `Verify`) | **`CONFIRMED`** | In Algorithm 3 (`SILMARILS.tex` lines 1028–1037, Eq. (5)) and `verify_inner` (`src/signature.rs` lines 174–192), valid signatures enforce $\sigma_4 \neq 0$ and one linear equation in $r$ with public nonzero coefficient $w_0 \sigma_4$, yielding $r = \frac{w_1(\sigma_1\sigma_2 - \sigma_5) - w_0(\sigma_1\sigma_2 - \sigma_3)}{w_0 \sigma_4}$ in $0$ oracle queries (`1000/1000` local C11 trials). This exposes $r$ on the wire before the designated verifier chooses to release it and contradicts the view-independence assumption on $(n, r)$ in Theorem 7 Game 3 (lines 1760–1762). |
| **`ATK-1b`** (Same-message malleation vs. `EUF-CMA^{¬DV}`) | **`OVERSTATED` (narrowed)** | Combining `ATK-1a` with the known-$r$ linear construction that the original authors already documented in Remark 2 (line 1426) and `src/signature.rs` (lines 481–537) yields $p^3(p-1)-1$ distinct valid signatures $\sigma' \neq \sigma$ on an *already-signed* message $M$ (`1000/1000` local C11 trials). However, Definition 6 (lines 1382–1391) defines standard $\mathsf{EUF\text{-}CMA}^{\neg\mathsf{DV}}$ only for an *unqueried* message $M^\star$, which remains protected by $k_{\mathrm{sig}}$ (`0/1000` fresh-message forgeries). |
| **`ATK-1c`** (Cross-signer `verify_designated` forgery) | **`REFUTED` (withdrawn)** | `SILMARILS` specifies $k_{\mathrm{sig}}$ as a **per-pair** TLS-derived secret between each signer and the designated verifier (Section 1.2 line 253, Section 5 line 1261, `src/signature.rs` lines 20–21, 95). Our initial C11 test mistakenly reused Alice's `k_sig` when calling `verify_designated` under Carl's public key; under distinct pairwise keys, cross-signer acceptance is `0/1000`. Withdrawn from active claims. |
| **`ATK-2a`** (Unauthenticated `r* = 1` input to `verify_with_receipt`) | **`OVERSTATED` (narrowed)** | `SILMARILS.tex` defines no `verify_with_receipt` algorithm (leaving ledger integration out of scope in Section 1.2, line 254), `src/signature.rs` (line 207) assumes `receipt` was previously released by the designated verifier, and both $K'$-cancellation (for JSI simulatability in Theorem 4) and the known-$r$ linear solver (Remark 2) were already disclosed by the original authors. |
| **`ATK-2b`** (Bare DV-released receipt reuse in `verify_with_receipt`) | **`OVERSTATED` (narrowed)** | Valid strictly as a Rust helper API observation (`src/signature.rs` lines 207–212): `verify_with_receipt(&sig, &pk, receipt)` omits `message` (diverging from `README.md` line 15 and the comment at lines 208–209), and third parties lack `k_sig` to test $r \stackrel{?}{=} H(M, n)$. Publishing a bare scalar $r_A$ without an authenticated `(pk, M_A, sig)` envelope therefore allows Remark 2 tuples to pass `verify_with_receipt` across messages, though `SILMARILS.tex` itself omits this helper and targets JSI non-transferability of signer conviction. |
| **`ATK-3`** (Section 5.2 hidden-parameter $2 \times 2$ linear system) | **`OVERSTATED` (narrowed)** | In `SILMARILS.tex` Section 5.2 (lines 1302–1328), Lagrange weights at zero satisfy $C_w = \lambda_0 w_0 + \lambda_1 w_1 \equiv 0$, making the two linear equations identical scalar multiples ($\det \equiv 0$, `1000/1000`) under a $(p-1)$-fold fiber on $s = K'$. However, Section 5.2 is paper-only (absent from `src/signature.rs`), unused by `Sign`, `Verify`, or the Theorem 4 simulator, and non-identifiability of $K' = \mathrm{HMAC}_K(M)$ is beneficial for key hiding. |
| **`ATK-4`** (Three-party Section 4.1 wrapper completeness & forwarding transferability) | **`CONFIRMED` (paper-only)** | In the paper-only three-party specification (Section 4.1, Algorithms 4–8 and lines 1088, 1184–1187), $(M, \sigma_{\mathrm{alg}})$ is not sent to $\mathcal{P}_3$, who cannot recompute secret-keyed, six-coin randomized $\sigma_{\mathrm{alg}}$ from $M$ (`0/1000` verbatim completeness). If $(M, \sigma_{\mathrm{alg}})$ is forwarded via $\mathcal{P}_2$, holder $\mathcal{P}_2$ lacks $k_{\mathrm{sig}}$ (Algorithm 3 line 1026, `src/signature.rs` line 97) to check $V = 0$ during signing, allowing a single active corrupt $\mathcal{P}_1$ to induce $z_2 \neq \bot$ and $z_3 = \bot$ (`1000/1000` vs. Theorem 8's $1/p$ bound). |
| **`ATK-5a`** (Algorithm 6 `ElsIf` branch order) | **`OVERSTATED` (narrowed)** | Algorithm 6 (`SILMARILS.tex` lines 1157–1161) explicitly includes Protocol 18.7's key-only $(k_1, k_2)$ broadcast when $\mathcal{P}_1$ declares $\mathcal{P}_3$ corrupt. Because honest $\mathcal{P}_1$ already broadcast `"accept"` at line 1130, placing `ElsIf (P_3 reject ∧ P_1 accept)` at line 1151 ahead of line 1157 causes literal sequential evaluation to broadcast $(x, \sigma)$ (`1000/1000`), whereas swapping the two `ElsIf` guards restores `0/1000` exposure. |
| **`ATK-5b`** (Theorems 6 & 7 ROM/QROM proof reductions) | **`CONFIRMED` (proof gaps)** | In Theorems 6 and 7 (`SILMARILS.tex` lines 1578–1589 and 1721–1805), Case 2 reduces an adversary that already queried $H(M^\star, n^\star)$ to post-sampled Lemma 5 (`CoreForge`); Theorem 7 Game 2 invokes single-query measure-and-reprogram (Lemma 6, stated with an additive $O(q_H^2/|\mathcal{Y}|)$ term) to reprogram unmeasured hidden PRF points $(M_i, n_i)$; and Game 3 (line 1760) treats $(n, r)$ on signed messages as independent of $\mathcal{A}$'s view. These are proof-reduction gaps rather than a polynomial-time forgery on unqueried messages. |

---

## 3. Exact Scope of the Standalone C11 Harness and Lean 4.31.0 Files

### 3.1 Standalone C11 Reimplementation (`experiments/`)

- `experiments/sf_silmarils_eval.c` implements four-limb 256-bit `secp256k1` $\mathbb{F}_p$ arithmetic ($p = 2^{256} - 2^{32} - 977$), SHA-256, HMAC-SHA256, HKDF-SHA256, and a deterministic HMAC-SHA256 DRBG in C11, reproducing the exact HKDF/HMAC domain tags (`"pk-params"`, `"silmarils-public-key"`, `"silmarils-nonce"`, `"silmarils-pmk"`) and equations of `eternax-ai/silmarils-paper/src/signature.rs` alongside our candidate repair `SF-SILMARILS`.
- **Important benchmark caveat**: All trial counts (`1,000` trials) and latencies (`10,000` iterations: `22.70 µs` `SILMARILS` sign / `9.21 µs` verify vs. `12.62 µs` `SF-SILMARILS` sign / `10.95 µs` designated verify / `10.17 µs` receipt verify on an x86-64 AMD Ryzen Threadripper 7960X workstation) are measured on **our local C11 reimplementation**, not by running the authors' `ark-secp256k1` Rust crate (for which the original authors' Criterion snapshot in `benches/BENCHMARK.md` reports `25.9 µs` signing and `4.8 µs` verification on `64 B` messages on Apple M1 Pro). In particular, our C11 harness computes modular inverses via Fermat exponentiation ($a^{p-2} \bmod p$), so reducing signing inversions from two (`SILMARILS`) to one (`SF-SILMARILS`) accounts for a substantial portion of the local C11 signing speedup alongside the `160 B -> 64 B` (`2.50×`) signature compression.

### 3.2 Simplified Algebraic Scope of the Lean 4.31.0 Modules (`VerifiedSFSILMARILS/`)

The four Lean 4.31.0 modules (`28` zero-`sorry` theorems audited via `#print axioms` in `VerifiedSFSILMARILS/Audit/Axioms.lean`) are retained unchanged to preserve CI compatibility. They formalize **abstract field identities over `[Field F]`, finite option-branch outputs, and rational/integer arithmetic inequalities over `ℚ` and `ℕ`** — **not** full cryptographic protocol executions, SHA-256/HMAC reductions, or QROM quantum-state models:

- `VerifiedSFSILMARILS/SILMARILSFalsification.lean` (`7` algebraic & finite-branch lemmas):
  - `silmarils_honest_signature_satisfies_verify`: algebraic acceptance of Eq. (4) under Eq. (5) when $\sigma_4 \neq 0$ (note: a source comment refers to Eq. (4) as "Eq. (2)").
  - `atk1_closed_form_receipt_extraction`: exact algebraic identity solving $\mathsf{SSS}_{2,2}^{-1}(V_0, V_1) = 0$ for $r$ (`ATK-1a`; note: a source comment refers to Theorem 7 as "Theorem 5").
  - `atk1_strong_euf_and_cross_pk_malleability` and `atk2_zerokey_third_party_receipt_forgery`: historical identifiers proving the known-$r$ linear construction from `SILMARILS` Remark 2 (`forgeForReceipt` satisfies `silmarilsVerifyInner` for any given `(w0', w1', r)`). As noted in Section 2, this reflects pre-release same-message malleability (`ATK-1b`) and bare-scalar `verify_with_receipt` lack of message binding (`ATK-2b`), not unqueried-message `EUF-CMA` or per-pair `k_sig` cross-signer forgery.
  - `atk3_lagrange_weight_sum_identically_zero` and `atk3_hidden_parameter_fiber_indistinguishability`: $C_w \equiv 0$ and $(p-1)$-fold fiber invariance for the unused Section 5.2 system (`ATK-3`).
  - `atk4_atk5_three_party_transfer_and_alg6_secrecy_collapse`: historical identifier checking two small Boolean/Option helper definitions modeling forwarded-$\sigma_{\mathrm{alg}}$ holder/verifier outputs (`ATK-4`) and literal sequential `If / ElsIf` branch selection in Algorithm 6 (`ATK-5a`).
- `VerifiedSFSILMARILS/TwoPartyMaskedShamirTDV.lean` (`7` field & injection lemmas): checks `SF-SILMARILS-2P` Shamir reconstruction completeness, slope recovery $a = (s_0 - u_1)/w_0$, fixed-$s_0$ uniqueness of $t_1$, unique target mask $u_2^\star$, additive mask bijection $u_2 \mapsto t_1$, pointwise equality of `sfSignCore` and `sfSimDVCore` on identical $s_0$ inputs, and tuple equality under an assumed injective tag function `hBind`.
- `VerifiedSFSILMARILS/ThreePartyBroadcastIC.lean` (`7` ring/field & option-branch lemmas): checks affine IC linear consistency, honest `(some m, some m)` transfer output, independence of `(k1, k2)` from `x`, additive view bijection $x' \mapsto x' + e(x_0 - x_1)$, branch agreement $z_2 = z_3$ under `ICResolution`, unique passing challenge $e$ for a bad tag, and unique slope $k_1$ for distinct points.
- `VerifiedSFSILMARILS/QROMBoundsAndFootprint.lean` (`7` rational/natural arithmetic lemmas): checks $1/p < 1$ for $p \ge 2$ over `ℚ` (note: comments refer to Theorems 6 and 7 as "Theorem 4/5"), $q_H/p + (1 - q_H/p)(1/p) \le (q_H + 1)/p$ over `ℚ`, rational sum composition, `max` bounds, $2^{255} < 2^{256} - 2^{32} - 977 < 2^{256}$, `160 B -> 64 B` wire arithmetic, and scalar/inversion count constants.

---

## 4. Revision Note (Changes from Initial December 2026 Draft)

1. **Withdrawn claim**: Removed the cross-signer `verify_designated` forgery claim (`ATK-1c`), fixing `experiments/sf_silmarils_eval.c` to test distinct per-pair channel keys (`0/1000` cross-signer acceptance).
2. **Narrowed claims & author credit**: Narrowed `ATK-1b` to pre-release same-message malleability (`0/1000` unqueried-message forgeries under Definition 6) while crediting `SILMARILS` Remark 2 for the known-$r$ linear construction; narrowed `ATK-2` to missing message binding for bare scalar receipts in `src/signature.rs:210` while crediting Theorem 4's intentional $K'$ cancellation and Section 1.2's out-of-scope ledger disclaimer; reframed Section 5.2 (`ATK-3`) as an unused paper-only derivation; and reframed Algorithm 6 (`ATK-5a`) as a reversed `ElsIf` guard order while crediting lines 1157–1161 for Protocol 18.7's key-only $(k_1, k_2)$ broadcast.
3. **Citation fixes**: Corrected theorem references in `arXiv:2605.03230v2` (`llncs` numbering) from "Theorems 4, 5, and 6" to **Theorems 6, 7, and 8**.
4. **Measurement & scope hygiene**: Removed 1-bit LSB parity distinguisher heuristics (`0.008` and `0.024`), documented the standalone C11 Fermat-inversion benchmark scope alongside the original authors' Rust Criterion figures, calibrated `SF-SILMARILS` as a candidate repair with a security analysis sketch, and documented the simplified algebraic scope of all four Lean 4.31.0 modules.

---

## 5. Repository Layout & Build Instructions

- `VerifiedSFSILMARILS/` — 4 Lean 4.31.0 modules (`28` zero-`sorry` algebraic and arithmetic lemmas) + `Audit/Axioms.lean`.
- `experiments/` — Standalone C11 256-bit `secp256k1` $\mathbb{F}_p$ evaluation harness (`sf_silmarils_eval.c`, `build_c11.bat`, `benchmark_results.json`, `plot_silmarils_figures.py`).
- `paper/` — Revised `IEEEtran` preliminary working paper (`main.pdf`, `main.tex`, `refs.bib`, `figures/fig_silmarils_evaluation.pdf`).

```bash
lake build
lake env lean VerifiedSFSILMARILS/Audit/Axioms.lean
```
