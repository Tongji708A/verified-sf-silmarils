# `[Preliminary Work]` `verified-sf-silmarils`: Closed-Form Receipt Extraction, Zero-Key Receipt Forgery & Broadcast Secrecy Cryptanalysis of `SILMARILS` (`arXiv:2605.03230v2`) and Masked-Shamir Repair (`SF-SILMARILS`) in Lean 4.31.0 & C11

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, Disclaimer & Original Authors' Rights Notice**
> - **Preliminary Work Status**: This repository and its companion manuscript (`paper/main.pdf`) constitute an **unrefereed preliminary working draft** (December 2026, not yet peer-reviewed), shared strictly `"AS IS"` without warranty of any kind for academic verification and discussion.
> - **Original Authors' Rights**: All intellectual property, credit, and rights for the external scheme and reference repository analyzed in this study — **`SILMARILS`** (*"SILMARILS: Information-Theoretic and Quantum-Secure Designated-Verifier Signatures"*, `arXiv:2605.03230v2`, by Hassan Khodaiemehr, Khadijeh Bagheri, Chen Feng, and Dariia Porechna, and official Rust reference `https://github.com/eternax-ai/silmarils-paper`) — belong exclusively to their original authors. This repository provides an independent machine-checked Lean 4.31.0 formalization, reproducible 256-bit `secp256k1` $\mathbb{F}_p$ C11 benchmarks, and a repaired preimage-committed masked-Shamir & branch-safe broadcast IC construction (`SF-SILMARILS`).
> - **Author & Affiliation**: **Hao Xu** (`hxu@tongji.edu.cn`), College of Electronic and Information Engineering, Tongji University, Shanghai, China.

---

## 1. What Problems We Found in `SILMARILS` (`arXiv:2605.03230v2`) & How We Improved It (`SF-SILMARILS`)

`SILMARILS` (`arXiv:2605.03230v2` and official Rust reference `eternax-ai/silmarils-paper`) proposes a $2$-out-of-$2$ Shamir secret-sharing ($\mathsf{SSS}_{2,2}$) signature framework over the $256$-bit `secp256k1` prime field $\mathbb{F}_p$, claiming information-theoretically hidden transferable receipts $r = H(M, \mathrm{HMAC}_{k_{\mathrm{sig}}}(M))$, ROM/QROM $\mathsf{EUF\text{-}CMA}^{\neg\mathsf{DV}}$ security against non-designated parties, closed-form hidden-parameter extraction (§5.2), and $1/p$-secure three-party broadcast IC authentication (Theorem 6). Our formal and empirical audit uncovered **five polynomial-time breaks (`1,000 / 1,000` across `1,000` 256-bit `secp256k1` $\mathbb{F}_p$ C11 trials)** refuting every two-party and three-party claim:

| Failure ID | Target in `SILMARILS` (`arXiv:2605.03230v2` & `src/signature.rs`) | Root Algebraic / Protocol Defect | Empirical Break (`1,000` 256-Bit `secp256k1` $\mathbb{F}_p$ Trials on AMD Ryzen TR 7960X) | Our Improvement in `SF-SILMARILS` |
| :--- | :--- | :--- | :--- | :--- |
| **`ATK-1`** | `Verify` (Alg. 3, §4.2), Theorem 5 Game 3 (line 1760) & `src/signature.rs:107` | $\mathsf{SSS}_{2,2}^{-1}(V_0, V_1) = 0$ is a single linear equation in $r$ with public nonzero coefficient $w_0 \sigma_4$, giving $r = \frac{w_1(\sigma_1\sigma_2 - \sigma_5) - w_0(\sigma_1\sigma_2 - \sigma_3)}{w_0\sigma_4}$ | **`1000 / 1000` (`100.0%`)** `0`-query closed-form extraction of secret $r$, **`1000 / 1000`** Strong-EUF-CMA forgery & **`1000 / 1000`** cross-signer impersonation | Masks second Shamir share $t_1 = s_1 + u_2$ with fresh RO output $u_2 = H_2(\mathsf{ctx} \parallel \rho)$ keyed by hidden preimage $\rho$ -> **`0 / 1000`** receipt leaks or Strong-EUF forgeries (even after $\rho$ release!) |
| **`ATK-2`** | Third-party TDV receipt mode (§1.2, §6) & `verify_with_receipt` (`src/signature.rs:210`) | `verify_with_receipt(&sig, &pk, receipt)` omits `message` completely, third parties lack $k_{\mathrm{sig}}$ to verify $r$, and signer secret $K'$ cancels identically | **`1000 / 1000` (`100.0%`)** `0`-key universal receipt forgery on arbitrary $(M^\star, \mathsf{pk})$ & **`1000 / 1000`** cross-message / cross-PK replay of genuine DV receipts | Full-tuple context commitment $c = H_{\mathrm{bind}}(\mathsf{pk}_{\mathcal{S}} \parallel \mathsf{id}_{\mathcal{V}} \parallel M \parallel s_0 \parallel t_1 \parallel \rho) \in \mathcal{L}_{\mathcal{V}}$ + **`2.50×` smaller `64 B` signatures** (`1.80×` faster signing: `12.63 µs` vs `22.77 µs`) |
| **`ATK-3`** | §5.2 Hidden-Parameter Extraction (`lines 1302–1328`) | Degree-1 Lagrange weights at $0$ satisfy $C_w = \lambda_0 w_0 + \lambda_1 w_1 \equiv 0$, and all $p-1$ values $s^\star \in \mathbb{F}_p \setminus \{r\}$ share an identical 5-tuple fiber | **`1000 / 1000` (`100.0%`)** singular $2 \times 2$ extraction determinant ($\det = 0$, $C_w = 0$) -> **`0 / 1000`** unique recovery of $s = K'$ | Eliminates redundant 5-tuple fiber; `SF-SILMARILS-2P` uniquely extracts Shamir slope $a = (s_1 - s_0)/(w_1 - w_0)$ (`w_1 \neq w_0`, **`1000 / 1000`**) while maintaining $\Delta_{\mathrm{TV}} = 0$ JSI simulation (`Adv = 0.008`) |
| **`ATK-4`** | Three-Party `SILMARILS` (§4.1 lines 1088, 1184 & Theorem 6) | Verbatim $\mathcal{P}_3$ cannot recompute 6-coin randomized $\sigma_{\mathrm{alg}}$ from $M$; if forwarded, holder $\mathcal{P}_2$ lacks $k_{\mathrm{sig}}$ to check $V = 0$ during Signing | **`0 / 1000` (`0.0%`)** verbatim 3P honest acceptance & **`1000 / 1000` (`100.0%`)** patched 3P corrupt-$\mathcal{P}_1$ transferability break ($z_2 \neq \bot, z_3 = \bot$) | Salted digest $x = H_{\mathrm{3p}}(\mathsf{id}_{\mathcal{P}_1} \parallel M \parallel \eta)$ verified identically by $\mathcal{P}_2$ before IC and by $\mathcal{P}_3$ in Transfer -> **`1000 / 1000`** honest 3P & **`0 / 1000`** transferability breaks |
| **`ATK-5`** | Alg. 6 IC Consistency Checks (`lines 1148–1162`) & Theorems 4/5 Case-2 `CoreForge` Reduction | `ElsIf P_3 reject ∧ P_1 accept` precedes `ElsIf P_1 says P_3 corrupt` (dead code), broadcasting $(x, \sigma)$ on active $\mathcal{P}_3$ reject; Case 2 pre-queries $r^\star$ (`Pr = 1 > 1/p`) | **`1000 / 1000` (`100.0%`)** active-$\mathcal{P}_3$ cleartext leak of secret $x$ ($d_{\mathrm{var}} = 1 - 1/p$ vs claimed $\varepsilon_{\mathrm{sec}} = 0$) | Key-only $(k_1, k_2)$ reveal on `V_REJECT` ($\varepsilon_{\mathrm{sec}} = 0$, `Adv = 0.024`) + programming-free compressed-oracle QROM proof giving tight $(q_H + 1)/p$ bound |

---

## 2. What We Accomplished (`28` Machine-Checked Lean 4.31.0 Theorems, Zero `sorry`)

All `28` theorems across four modules compile from scratch under Lean `v4.31.0` + Mathlib `v4.31.0` with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit in `VerifiedSFSILMARILS/Audit/Axioms.lean` (`0 sorryAx`, `0` custom axioms):

| Module | Lean Theorem Identifier | Formalized Statement |
| :--- | :--- | :--- |
| `SILMARILSFalsification` | `silmarils_honest_signature_satisfies_verify` | Honest 5-tuple `SILMARILS` signature satisfies `silmarilsVerifyInner` when $\sigma_4 \neq 0$ |
| `SILMARILSFalsification` | `atk1_closed_form_receipt_extraction` | Every valid signature deterministically leaks $r = \frac{w_1(\sigma_1\sigma_2 - \sigma_5) - w_0(\sigma_1\sigma_2 - \sigma_3)}{w_0\sigma_4}$ (`ATK-1`) |
| `SILMARILSFalsification` | `atk1_strong_euf_and_cross_pk_malleability` | Extracted/released $r$ enables closed-form Strong-EUF-CMA & arbitrary cross-PK forgery (`ATK-1b/1c`, `ATK-2b/2c`) |
| `SILMARILSFalsification` | `atk2_zerokey_third_party_receipt_forgery` | Zero-key third-party receipt forgery on arbitrary $r^\star$ and victim $\mathsf{pk}$ without $K$ or $k_{\mathrm{sig}}$ (`ATK-2a`) |
| `SILMARILSFalsification` | `atk3_lagrange_weight_sum_identically_zero` | Section 5.2 Lagrange weight sum $C_w = \lambda_0 w_0 + \lambda_1 w_1 \equiv 0$ identically (`ATK-3a`) |
| `SILMARILSFalsification` | `atk3_hidden_parameter_fiber_indistinguishability` | Exact $(p-1)$-fold fiber invariance: every $s^\star \neq r$ reproduces identical $(\sigma_1,\dots,\sigma_5)$ (`ATK-3b`) |
| `SILMARILSFalsification` | `atk4_atk5_three_party_transfer_and_alg6_secrecy_collapse` | Patched 3P corrupt-$\mathcal{P}_1$ transferability break ($z_2 \neq \bot, z_3 = \bot$) & Alg. 6 cleartext leak of $x$ (`ATK-4/5`) |
| `TwoPartyMaskedShamirTDV` | `sf_2p_shamir_completeness_unconditional` | `SF-SILMARILS-2P` achieves `100%` unconditional completeness (`0` rejection error) |
| `TwoPartyMaskedShamirTDV` | `sf_2p_unique_rank2_slope_extraction` | Rank-2 Shamir slope extractor uniquely recovers $a = (s_0 - u_1)/w_0$ on every valid signature |
| `TwoPartyMaskedShamirTDV` | `sf_2p_same_s0_unique_valid_t1_nonmalleability` | Fixed-$s_0$ uniqueness ($t_1 = t'_1$) blocks signature malleation even after receipt $\rho$ release |
| `TwoPartyMaskedShamirTDV` | `sf_2p_fresh_mask_unique_target_forge_bound` | Fresh-$s_0^\star$ forgery holds for a unique mask $u_2^\star \in F$ (`1/|F|` acceptance bound) |
| `TwoPartyMaskedShamirTDV` | `sf_2p_hidden_receipt_mask_bijection` | `Equiv` bijection $u_2 \mapsto t_1$ hides $\rho$ information-theoretically prior to RO query at $\rho$ |
| `TwoPartyMaskedShamirTDV` | `sf_2p_jsi_simulator_transcript_bijection` | Pointwise identity between `sfSignCore` and `sfSimDVCore` (`\Delta_{TV} = 0` JSI simulatability) |
| `TwoPartyMaskedShamirTDV` | `sf_2p_context_bound_receipt_blocks_replay` | Collision-free $H_{\mathrm{bind}}$ locks $(\mathsf{pk}, \mathsf{id}_{\mathcal{V}}, M, \sigma, \rho)$, blocking cross-message & cross-PK replay |
| `ThreePartyBroadcastIC` | `sf_3p_honest_ic_consistency_identity` | Honest $(\mathcal{P}_1, \mathcal{P}_2)$ satisfy $\sigma_e = k_1 x_e + k'_2 + e k_2$ across all $e \in F$ |
| `ThreePartyBroadcastIC` | `sf_3p_honest_end_to_end_completeness` | Honest $(\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3)$ achieve `100%` exact end-to-end transfer completeness |
| `ThreePartyBroadcastIC` | `sf_3p_active_p3_reject_never_exposes_secret` | Key-only $(k_1, k_2)$ response on `V_REJECT` is invariant across all secret messages $x_0, x_1$ |
| `ThreePartyBroadcastIC` | `sf_3p_active_p3_view_blinding_bijection` | `Equiv` bijection $x' \mapsto x' + e(x_0 - x_1)$ establishes exact $\varepsilon_{\mathrm{sec}} = 0$ active-$\mathcal{P}_3$ secrecy |
| `ThreePartyBroadcastIC` | `sf_3p_corrupt_p1_resolution_branches_exact_transfer` | Both `p2FaultBroadcast` and `vRejectKeyReveal` enforce deterministic $z_3 = z_2$ transferability |
| `ThreePartyBroadcastIC` | `sf_3p_corrupt_p1_bad_tag_unique_passing_challenge` | Invalid tag $\sigma \neq k_1 x + k_2$ passes $\mathcal{P}_3$'s check for at most one challenge $e \in F$ ($\varepsilon_{\mathrm{trans}} \le 1/p$) |
| `ThreePartyBroadcastIC` | `sf_3p_corrupt_p2_forgery_unique_secret_slope` | Forged $x^\star \neq x$ matches $\sigma^\star = k_1 x^\star + k_2$ for a unique secret slope $k_1 \in F$ ($\varepsilon_{\mathrm{uf}} \le 1/p$) |
| `QROMBoundsAndFootprint` | `coreforge_post_sampling_incompatible_with_pre_query_forgery` | Pre-queried $r^\star$ achieves success `1 > 1/p` ($p \ge 2$), refuting Theorem 4/5's Case-2 `CoreForge` reduction |
| `QROMBoundsAndFootprint` | `sf_2p_qrom_compressed_oracle_forgery_bound` | Programming-free QROM compressed-oracle bound $\frac{q_H}{p} + (1 - \frac{q_H}{p})\frac{1}{p} \le \frac{q_H + 1}{p}$ |
| `QROMBoundsAndFootprint` | `sf_2p_strong_euf_cma_total_advantage_bound` | Composed `Strong-EUF-CMA^{¬DV}` bound $\mathsf{Adv}^{\mathrm{qPRF}} + \frac{q_H + 1}{p} + \frac{q_H^2}{2p}$ |
| `QROMBoundsAndFootprint` | `sf_3p_quantum_fds_simulation_error_bound` | Quantum $f_{\mathsf{DS}}$ trace-distance bound $\max(\varepsilon_{\mathrm{corr}}+\varepsilon_{\mathrm{sec}}, \varepsilon_{\mathrm{uf}}, \varepsilon_{\mathrm{trans}}) \le 1/p$ |
| `QROMBoundsAndFootprint` | `secp256k1_field_prime_256bit_scale` | Exact 256-bit `secp256k1` prime $p = 2^{256} - 2^{32} - 977$ satisfies $2^{255} < p < 2^{256}$ |
| `QROMBoundsAndFootprint` | `sf_silmarils_signature_wire_compression` | `2.50×` signature wire compression (`160 B -> 64 B`) and `2.00×` `(sig + receipt)` compression (`192 B -> 96 B`) |
| `QROMBoundsAndFootprint` | `sf_silmarils_field_op_and_trng_reduction` | `6×` reduction in per-signature TRNG scalars (`6 -> 1`) and `0` online random inversions (`2 -> 0`) |

---

## 3. Open Problems Encountered During Verification & Our Solutions

1. **Open Problem 1 — Preventing Cross-Message Replay of Bare `32 B` Receipts After Public Release**:
   - *Challenge*: Even after hiding the receipt preimage $\rho = F_{k_{\mathrm{sig}}}(\texttt{"rcpt"} \parallel \mathsf{ctx})$ inside $u_1 = H_1(\mathsf{ctx} \parallel \rho)$ and $u_2 = H_2(\mathsf{ctx} \parallel \rho)$ to defeat `ATK-1`, if a validator registry $\mathcal{L}_{\mathcal{V}}$ only whitelisted the raw preimage $\rho \in \mathcal{L}_{\mathcal{V}}$, an adversary who observed $\rho$ after release could evaluate $H_1, H_2$ on a *new* message $M^\star \neq M$ with $\rho$ as input and solve for $t_1^\star$.
   - *Our Solution*: Keep the wire receipt at `32 B` ($\rho \in \mathbb{F}_p$) while indexing the validator registry by the full-tuple digest $c = H_{\mathrm{bind}}(\mathsf{pk}_{\mathcal{S}} \parallel \mathsf{id}_{\mathcal{V}} \parallel M \parallel s_0 \parallel t_1 \parallel \rho) \in \mathcal{L}_{\mathcal{V}}$, reducing any cross-message, cross-signer, or signature-malleation replay strictly to a SHA-256 / QROM collision (`0 / 1000` empirical, $\le q_H^2/(2p)$ QROM).
2. **Open Problem 2 — Eliminating Measure-and-Reprogram Multiplicative Loss in QROM TDV Proofs**:
   - *Challenge*: `SILMARILS` Theorem 5 attempted to reprogram the quantum random oracle $H$ at hidden PRF nonces $(M_i, n_i)$ across $q_S$ signing queries, which both misapplies single-query measure-and-reprogram (which measures an adversary query rather than choosing a hidden point) and incurs $(2q_H + 1)^{2q_S}$ loss.
   - *Our Solution*: Evaluate $H_1, H_2$ honestly on $(\mathsf{ctx}, \rho)$ without any random-oracle programming during signing, and apply Zhandry's compressed-oracle database measurement *once* after the adversary halts; because $\rho^\star$ for any fresh $(M^\star, s_0^\star)$ is independent of the size-$q_H$ compressed database, we obtain a tight linear QROM bound $(q_H + 1)/p$.

---

## 4. Repository Layout & Reproducibility

- `VerifiedSFSILMARILS/` — 4 Lean 4.31.0 proof modules (`28` zero-`sorry` theorems) + `Audit/Axioms.lean`.
- `experiments/` — Standalone C11 256-bit `secp256k1` $\mathbb{F}_p$ + SHA-256 / HMAC-SHA256 / HKDF-SHA256 falsification & repair benchmark suite (`sf_silmarils_eval.c`, `build_c11.bat`, `benchmark_results.json`, `plot_silmarils_figures.py`).
- `paper/` — 4-page `IEEEtran` preliminary working paper (`main.pdf`, `main.tex`, `refs.bib`, `figures/fig_silmarils_evaluation.pdf`).

```bash
lake build
lake env lean VerifiedSFSILMARILS/Audit/Axioms.lean
```
