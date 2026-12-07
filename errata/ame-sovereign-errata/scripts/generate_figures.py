#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate all 4 publication-grade Okabe-Ito figures strictly from live JSON results."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_VERMILION = "#D55E00"
C_GREEN = "#009E73"
C_ORANGE = "#E69F00"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_DARK = "#222222"

plt.rcParams.update({
    "font.family": "DejaVu Serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})


def save_both(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    plt.close(fig)


def make_fig1(audit: dict) -> None:
    rc = audit["open_review_counts"]
    hist = {int(k): int(v) for k, v in audit["reduction_depth_histogram"].items() if int(k) >= 1}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), gridspec_kw={"wspace": 0.28})

    # Panel A: Open Review Breakdown
    labels = ["Confirmed\n(Valid Open)", "Flagged\n(Defective Stmt)", "Known\n(Literature)"]
    vals = [rc["confirmed"], rc["flagged"], rc["known"]]
    colors = [C_GREEN, C_VERMILION, C_BLUE]
    total = sum(vals)
    bars = ax1.bar(labels, vals, color=colors, width=0.58, edgecolor=C_DARK, linewidth=0.7)
    ax1.set_ylabel("Reviewed Entries (count)")
    ax1.set_title("(a) LTS Open-Review Audit (n = 9,835)")
    ax1.set_ylim(0, max(vals) * 1.18)
    ax1.grid(axis="y", linestyle=":", alpha=0.5)
    for bar, v in zip(bars, vals):
        pct = 100.0 * v / total
        ax1.text(
            bar.get_x() + bar.get_width() / 2.0,
            v + max(vals) * 0.025,
            f"{v:,}\n({pct:.1f}%)",
            ha="center", va="bottom", fontsize=8.5, fontweight="bold",
        )

    # Panel B: Reduction-Depth Histogram (log y-axis)
    depths = sorted(hist.keys())
    counts = [hist[d] for d in depths]
    bar_colors = [C_BLUE if d <= 4 else (C_ORANGE if d <= 10 else C_VERMILION) for d in depths]
    ax2.bar(depths, counts, color=bar_colors, edgecolor=C_DARK, linewidth=0.45, width=0.78)
    ax2.set_yscale("log")
    ax2.set_xlabel("Reduction Chain Depth (number of .R_k steps)")
    ax2.set_ylabel("Reduction Files (log scale)")
    ax2.set_title(f"(b) Reduction Depth Tail (N = {audit['reduction_files_total']:,}, max = {audit['reduction_max_depth']})")
    ax2.set_xticks([1, 5, 10, 15, 20, 26])
    ax2.grid(axis="y", linestyle=":", alpha=0.5)
    ax2.annotate(
        f"Depth-26 tail\n(e.g., Erdos142)",
        xy=(26, hist.get(26, 1)),
        xytext=(16.5, max(counts) * 0.12),
        arrowprops={"arrowstyle": "->", "color": C_VERMILION, "lw": 1.1},
        fontsize=8.3, color=C_VERMILION, fontweight="bold",
        bbox={"boxstyle": "round,pad=0.25", "fc": "#FFF5F0", "ec": C_VERMILION, "lw": 0.7},
    )

    save_both(fig, "fig1_lts_corpus_audit")


def make_fig2(rust: dict) -> None:
    spec = rust["cycle_phase_spectrum"]
    ns = [row["n"] for row in spec]
    res = [row["min_nontrivial_re"] for row in spec]

    fig, ax = plt.subplots(figsize=(7.6, 3.7))
    ax.axhline(0.0, color=C_DARK, linestyle="--", linewidth=1.0, label=r"Stability boundary $\operatorname{Re}(\lambda)=0$")
    ax.axhspan(0.0, 1.7, color=C_GREEN, alpha=0.07)
    ax.axhspan(-0.55, 0.0, color=C_VERMILION, alpha=0.07)

    ax.plot(ns, res, color=C_BLUE, linewidth=1.6, zorder=3)
    for n, r in zip(ns, res):
        col = C_GREEN if n < 4 else (C_ORANGE if n == 4 else C_VERMILION)
        mk = "D" if n == 4 else "o"
        ms = 7.5 if n == 4 else 5.2
        ax.plot(n, r, marker=mk, color=col, markersize=ms, markeredgecolor=C_DARK, markeredgewidth=0.6, zorder=4)

    ax.annotate(
        r"$C_4$ critical boundary: $\lambda = \pm i$ ($\operatorname{Re}=0$)",
        xy=(4, 0.0), xytext=(6.8, 0.55),
        arrowprops={"arrowstyle": "->", "color": C_DARK, "lw": 1.1},
        fontsize=8.6, fontweight="bold",
        bbox={"boxstyle": "round,pad=0.3", "fc": "#FFF9EC", "ec": C_ORANGE, "lw": 0.9},
    )
    ax.text(2.8, 1.35, r"Stable ($c < 0$): $C_2, C_3$", color=C_GREEN, fontsize=8.6, fontweight="bold")
    ax.text(11.0, -0.44, r"Strictly unstable ($c > 0$): all $C_n,\; n \geq 5$", color=C_VERMILION, fontsize=8.6, fontweight="bold")

    ax.set_xlabel(r"Directed Cycle Length $n$ ($C_n$)")
    ax.set_ylabel(r"$\min_{1 \leq k < n} \operatorname{Re}(\lambda_k(M(C_n)))$")
    ax.set_title(r"MO-107437 Spectral Phase Transition of $M(C_n)$ (Routh Invariant $-2c(1-c)(2(c-1)^2+1)$)")
    ax.set_xticks(ns)
    ax.set_ylim(-0.55, 1.65)
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend(loc="upper right", frameon=True)

    save_both(fig, "fig2_cycle_phase_transition")


def make_fig3(moonlab: dict, qgtl: dict) -> None:
    cuts = moonlab["cut_purities"]
    cut_idx = np.arange(1, len(cuts) + 1)
    purities = [c["purity"] for c in cuts]
    tampered = moonlab["tampered_control_purity"]

    samples = qgtl["samples"]
    thetas = [s["theta"] for s in samples]
    g_num = [s["g_tt_qgtl"] for s in samples]
    g_ana = [s["g_tt_analytic"] for s in samples]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), gridspec_kw={"wspace": 0.28})

    # Panel A: 20-cut Scott Purity vs Tampered Control
    ax1.bar(cut_idx, purities, color=C_BLUE, edgecolor=C_DARK, linewidth=0.5, width=0.7,
            label=r"Valid $|W_5\rangle$ cuts ($\operatorname{Tr}(\rho_S^2)=1/8$)")
    ax1.axhline(0.125, color=C_GREEN, linestyle="--", linewidth=1.2, label=r"Scott lower bound $1/2^3 = 0.125$")
    ax1.axhline(tampered, color=C_VERMILION, linestyle="-.", linewidth=1.3,
                label=r"Tampered 1-sign-flip control ($71/512 \approx 0.1387$)")
    ax1.set_xlabel("Balanced 3-Qubit Cut Index (1..20)")
    ax1.set_ylabel(r"Reduced-State Purity $\operatorname{Tr}(\rho_S^2)$")
    ax1.set_title(r"(a) AME(6,2) $|W_5\rangle$ 20-Cut Purity (Moonlab)")
    ax1.set_xticks([1, 5, 10, 15, 20])
    ax1.set_ylim(0.115, 0.148)
    ax1.grid(axis="y", linestyle=":", alpha=0.5)
    ax1.legend(loc="upper right", fontsize=7.6, frameon=True)

    # Panel B: QGTL Fubini-Study geodesic metric
    ax2.plot(thetas, g_ana, color=C_DARK, linestyle="--", linewidth=1.2, label=r"Analytic $g_{\theta\theta} = 1/4$ ($F_Q = 1$)")
    ax2.scatter(thetas, g_num, color=C_VERMILION, s=26, zorder=4, label="QGTL C11 Fubini-Study velocity")
    ax2.set_xlabel(r"Geodesic Angle $\theta$ along $\exp(-i\frac{\theta}{2}X_0)|W_5\rangle$")
    ax2.set_ylabel(r"Quantum Metric $g_{\theta\theta}(\theta)$")
    ax2.set_title(r"(b) QGTL Fubini-Study Metric in $\mathbb{C}P^{63}$")
    ax2.set_xticks([0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi])
    ax2.set_xticklabels([r"$0$", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"])
    ax2.set_ylim(0.2495, 0.2505)
    ax2.grid(True, linestyle=":", alpha=0.5)
    ax2.legend(loc="lower right", fontsize=7.8, frameon=True)
    ax2.text(
        0.04, 0.90,
        f"19-ray KL basis: {qgtl['orth_pairs']}/171 pairs\n"
        f"orthogonal ($d_{{FS}} = \\pi/2$, max err {qgtl['max_orth_dev']:.1e})",
        transform=ax2.transAxes, fontsize=7.8, va="top",
        bbox={"boxstyle": "round,pad=0.28", "fc": "#F2F8FC", "ec": C_BLUE, "lw": 0.7},
    )

    save_both(fig, "fig3_ame6_purity_qgtl")


def make_fig4(rust: dict) -> None:
    ces = rust["a357127_first_counterexamples"]
    primes = rust["primes_3mod4_m2_t1"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), gridspec_kw={"wspace": 0.28})

    # Panel A: First 15 OEIS A357127 Conjecture 2 counterexamples (factor g/a)
    labels_a = [f"({c['n']},{c['m']})" for c in ces[:10]]
    factors = [c["factor"] for c in ces[:10]]
    y_pos = np.arange(len(labels_a))
    bars = ax1.barh(y_pos, factors, color=C_PURPLE, edgecolor=C_DARK, linewidth=0.6, height=0.65)
    bars[0].set_color(C_VERMILION)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels_a, fontsize=8.0)
    ax1.invert_yaxis()
    ax1.set_xlabel(r"Excess GCD Factor $\gcd((n^2+n+1)/p,\, m-n)$")
    ax1.set_title(f"(a) OEIS A357127 Conj. 2 Refutations (first 10 of {rust['a357127_conj2_counterexample_count']})")
    ax1.grid(axis="x", linestyle=":", alpha=0.5)
    for bar, c in zip(bars, ces[:10]):
        ax1.text(
            bar.get_width() + max(factors) * 0.02,
            bar.get_y() + bar.get_height() / 2.0,
            f"x{c['factor']} (p={c['a']})",
            va="center", fontsize=7.4,
        )
    ax1.set_xlim(0, max(factors) * 1.38)

    # Panel B: MO-298064 infinite family over F_p (p = 3 mod 4)
    ps = [row["p"] for row in primes]
    s0 = [row["S0"] for row in primes]
    s1 = [row["S1"] for row in primes]
    x = np.arange(len(ps))
    w = 0.36
    ax2.bar(x - w / 2, s0, width=w, color=C_VERMILION, edgecolor=C_DARK, linewidth=0.6, label=r"$|S_0|$ (trace $0$, always $0$)")
    ax2.bar(x + w / 2, s1, width=w, color=C_BLUE, edgecolor=C_DARK, linewidth=0.6, label=r"$|S_1|$ (trace $1$, always $p+1$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels([rf"$\mathbb{{F}}_{{{p}}}$" for p in ps], fontsize=8.5)
    ax2.set_ylabel("Symmetric Rank-1 2x2 Matrices")
    ax2.set_title(r"(b) MO-298064 Infinite Family ($p \equiv 3\; (\mathrm{mod}\; 4)$)")
    ax2.set_ylim(0, max(s1) * 1.18)
    ax2.grid(axis="y", linestyle=":", alpha=0.5)
    ax2.legend(loc="upper left", fontsize=8.0, frameon=True)
    for xi, v in zip(x, s1):
        ax2.text(xi + w / 2, v + 1.0, str(v), ha="center", va="bottom", fontsize=7.8, fontweight="bold")

    save_both(fig, "fig4_a357127_and_fp_inversions")


def main() -> int:
    audit = json.loads((ROOT / "data" / "lts_audit_metrics.json").read_text(encoding="utf-8"))
    rust = json.loads((ROOT / "results" / "rust_oracle_report.json").read_text(encoding="utf-8"))
    moonlab = json.loads((ROOT / "results" / "moonlab_ame6_report.json").read_text(encoding="utf-8"))
    qgtl = json.loads((ROOT / "results" / "qgtl_ame6_metric_report.json").read_text(encoding="utf-8"))

    make_fig1(audit)
    make_fig2(rust)
    make_fig3(moonlab, qgtl)
    make_fig4(rust)
    print(json.dumps({
        "figures_generated": [
            "paper/figures/fig1_lts_corpus_audit.pdf",
            "paper/figures/fig2_cycle_phase_transition.pdf",
            "paper/figures/fig3_ame6_purity_qgtl.pdf",
            "paper/figures/fig4_a357127_and_fp_inversions.pdf",
        ],
        "ok": True,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
