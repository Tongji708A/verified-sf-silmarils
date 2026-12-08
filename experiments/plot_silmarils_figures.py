# -*- coding: utf-8 -*-
import json, pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "experiments" / "benchmark_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.1,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.4,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(11.6, 3.35), constrained_layout=True)

c_orig = "#c62828"
c_sf   = "#1565c0"
c_acc  = "#2e7d32"

sil = DATA["silmarils"]
sf  = DATA["sf_silmarils"]

# Panel (a): Empirical Attack / Completeness Rates Across 1,000 256-bit F_p Trials
ax = axes[0]
cats = [
    "ATK-1\nLeak",
    "Strong\nEUF",
    "ATK-2\nForge",
    "ATK-3\nExtract",
    "ATK-4\n3P Ver.",
    "ATK-5\nSecrecy",
]
orig_vals = [
    sil["atk1_receipt_extract_ok"] / 10.0,
    sil["atk1_strong_euf_dv_ok"] / 10.0,
    sil["atk2_zerokey_receipt_forge_ok"] / 10.0,
    (1000 - sil["atk3_det_zero_hits"]) / 10.0,
    sil["atk4_3p_verbatim_honest_ok"] / 10.0,
    sil["atk5_3p_active_p3_secrecy_leak"] / 10.0,
]
sf_vals = [
    (1000 - sf["atk1_extract_blocked"]) / 10.0,
    (1000 - sf["strong_euf_blocked_with_rho"]) / 10.0,
    (1000 - sf["cross_msg_receipt_blocked"]) / 10.0,
    sf["slope_extract_ok"] / 10.0,
    sf["honest_3p_ok"] / 10.0,
    2.0 * sf["active_p3_secrecy_adv"] * 100.0,
]
x = np.arange(len(cats))
w = 0.36
b1 = ax.bar(x - w/2, orig_vals, w, label="SILMARILS (arXiv:2605.03230v2)", color=c_orig, alpha=0.9, edgecolor="black", linewidth=0.5)
b2 = ax.bar(x + w/2, sf_vals,   w, label="SF-SILMARILS (Ours)",            color=c_sf,   alpha=0.9, edgecolor="black", linewidth=0.5)
ax.set_ylabel("Empirical Rate (%) [1,000 256-bit F_p Trials]")
ax.set_title("(a) Falsification & Repair Across ATK-1..ATK-5")
ax.set_xticks(x)
ax.set_xticklabels(cats, fontsize=7.1)
ax.set_ylim(0, 136)
ax.grid(axis="y", linestyle="--", alpha=0.35)
for bar in b1:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width()/2, h + 1.8, f"{h:.0f}%", ha="center", va="bottom", fontsize=6.5, color=c_orig, fontweight="bold")
for bar in b2:
    h = bar.get_height()
    lbl = f"{h:.1f}%" if 0 < h < 10 else f"{h:.0f}%"
    xoff = bar.get_width()*0.68 if 0 < h < 15 else bar.get_width()/2
    ax.text(bar.get_x() + xoff, h + 1.8, lbl, ha="center", va="bottom", fontsize=6.4, color=c_sf, fontweight="bold")
ax.legend(loc="upper center", frameon=True, ncol=1, fontsize=7.0)

# Panel (b): Wire Footprint (Bytes) & Microbenchmark Latency (us)
ax = axes[1]
comp_labels = ["PK\n(B)", "SK\n(B)", "2P Sig\n(B)", "Sig+Rcpt\n(B)"]
orig_b = [sil["pk_bytes"], sil["sk_bytes"], sil["sig_bytes"], sil["sig_bytes"] + sil["receipt_bytes"]]
sf_b   = [sf["pk_bytes"],  sf["sk_bytes"],  sf["sig_bytes"],  sf["sig_bytes"] + sf["receipt_bytes"]]
x2 = np.arange(len(comp_labels))
w2 = 0.35
r1 = ax.bar(x2 - w2/2, orig_b, w2, label="SILMARILS (Bytes)",    color=c_orig, alpha=0.9, edgecolor="black", linewidth=0.5)
r2 = ax.bar(x2 + w2/2, sf_b,   w2, label="SF-SILMARILS (Bytes)", color=c_sf,   alpha=0.9, edgecolor="black", linewidth=0.5)
ax.set_ylabel("Wire Footprint over 256-bit F_p (Bytes)")
ax.set_title("(b) Key, Signature & Receipt Footprint")
ax.set_xticks(x2)
ax.set_xticklabels(comp_labels)
ax.set_ylim(0, 238)
ax.grid(axis="y", linestyle="--", alpha=0.35)
for bar in r1:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width()/2, h + 3.0, f"{int(h)}", ha="center", va="bottom", fontsize=6.8, color=c_orig, fontweight="bold")
tags = ["64", "32", "64\n(2.5×)", "96\n(2.0×)"]
for idx, bar in enumerate(r2):
    h = bar.get_height()
    xoff = bar.get_width()*0.62 if idx >= 2 else bar.get_width()/2
    ax.text(bar.get_x() + xoff, h + 3.0, tags[idx], ha="center", va="bottom", fontsize=6.5, color=c_sf, fontweight="bold")
ax.legend(loc="upper left", frameon=True, fontsize=7.0)

# Panel (c): Batch Ledger Footprint (KiB) & Signing Time (ms) vs Batch Size B
ax = axes[2]
batches = np.array([250, 500, 1000, 1500, 2000])
orig_kib = batches * (sil["sig_bytes"] + sil["receipt_bytes"]) / 1024.0
sf_kib   = batches * (sf["sig_bytes"]  + sf["receipt_bytes"])  / 1024.0
orig_ms  = batches * sil["sign_us"] / 1000.0
sf_ms    = batches * sf["sign_us"]  / 1000.0

l1 = ax.plot(batches, orig_kib, "o--", color=c_orig, linewidth=1.7, markersize=5, label="SILMARILS Sig+Rcpt (KiB)")
l2 = ax.plot(batches, sf_kib,   "s-",  color=c_sf,   linewidth=1.9, markersize=5, label="SF-SILMARILS Sig+Rcpt (KiB)")
ax.set_xlabel("Validator Batch Size B (Transactions)")
ax.set_ylabel("Cumulative Ledger Payload (KiB)")
ax.set_title("(c) Batch Payload & Signing Time Scaling")
ax.set_xticks(batches)
ax.set_ylim(0, 440)
ax.grid(True, linestyle="--", alpha=0.35)

ax2 = ax.twinx()
l3 = ax2.plot(batches, orig_ms, "^:",  color="#8e24aa", linewidth=1.5, markersize=4.5, label="SILMARILS Sign (ms)")
l4 = ax2.plot(batches, sf_ms,   "d-.", color=c_acc,     linewidth=1.6, markersize=4.5, label="SF-SILMARILS Sign (ms, 1.8×)")
ax2.set_ylabel("Batch Signing Time (ms)", color=c_acc)
ax2.tick_params(axis="y", labelcolor=c_acc)
ax2.set_ylim(0, 58)

lines = l1 + l2 + l3 + l4
labels = [ln.get_label() for ln in lines]
ax.legend(lines, labels, loc="upper left", frameon=True, fontsize=6.5)

pdf_out = FIG_DIR / "fig_silmarils_evaluation.pdf"
png_out = FIG_DIR / "fig_silmarils_evaluation.png"
fig.savefig(pdf_out, bbox_inches="tight")
fig.savefig(png_out, dpi=220, bbox_inches="tight")
print("SAVED:", pdf_out, png_out)
