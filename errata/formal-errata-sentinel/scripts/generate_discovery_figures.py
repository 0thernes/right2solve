#!/usr/bin/env python3
"""Generate publication-grade 300-DPI Okabe-Ito figures for Standalone Discovery Papers #1 and #2."""
from __future__ import annotations

import json
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
VERMILION = "#D55E00"
GREEN = "#009E73"
ORANGE = "#E69F00"
SKY = "#56B4E9"
PURPLE = "#CC79A7"
SLATE = "#444444"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def track_hopf_arc(k: int, d: int, eps_grid: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Track the continuous branch originating at lambda(0) = +i on C_k + eps*(0->d)."""
    a0 = np.zeros((k, k))
    for j in range(k):
        a0[j, (j + 1) % k] = 1.0
    xs, ys = [], []
    prev = 1.0j
    for eps in eps_grid:
        a = a0.copy()
        a[0, d] = eps
        b = np.diag(a.sum(axis=1))
        dm = np.diag(a.sum(axis=0))
        m = np.block([[b - a, -a], [a - b, dm]])
        ev = np.linalg.eigvals(m)
        nxt = ev[np.argmin(np.abs(ev - prev))]
        xs.append(nxt.real)
        ys.append(nxt.imag)
        prev = nxt
    return np.array(xs), np.array(ys)


def make_paper1_figures(out_dir: pathlib.Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    hopf = json.loads((DATA / "digraph_hopf_chord_census.json").read_text(encoding="utf-8"))

    # --- Figure 1: Re-Entrant Hopf Bifurcation Trajectories & Exact Sturm Thresholds ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.3), gridspec_kw={"width_ratios": [1.18, 1.0]})

    eps_grid = np.linspace(0.0, 1.0, 121)
    curves = [
        (8, 4, BLUE, "-", r"$C_8 + \varepsilon(0\to 4)$ ($\varepsilon^* \approx 0.7080$)"),
        (12, 4, VERMILION, "-", r"$C_{12} + \varepsilon(0\to 4)$ ($\varepsilon^* \approx 0.5661$)"),
        (12, 8, GREEN, "--", r"$C_{12} + \varepsilon(0\to 8)$ ($\varepsilon^* \approx 0.9847$)"),
        (16, 4, PURPLE, "-.", r"$C_{16} + \varepsilon(0\to 4)$ ($\varepsilon^* \approx 0.5169$)"),
    ]
    ax1.axvspan(-0.0085, 0.0, color="#FDE8E8", alpha=0.75, zorder=0)
    ax1.axvline(0.0, color=VERMILION, ls="--", lw=1.2, zorder=1)

    for k, d, col, ls, lbl in curves:
        xs, ys = track_hopf_arc(k, d, eps_grid)
        ax1.plot(xs, ys, color=col, ls=ls, lw=2.0, label=lbl, zorder=3)
        ax1.scatter([xs[-1]], [ys[-1]], color=col, s=36, edgecolor="black", linewidth=0.6, zorder=5)

    ax1.scatter([0.0], [1.0], color="black", s=52, marker="D", zorder=6, label=r"$\varepsilon = 0$: $\lambda = +i$")
    ax1.annotate(
        r"1st-order slope $\mathrm{Re}\,\lambda'(0) = +\frac{1}{5k} > 0$",
        xy=(0.0022, 0.992), xytext=(0.0012, 1.0035),
        fontsize=8.0, color=SLATE,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9),
    )
    ax1.text(-0.0078, 0.9625, "Open LHP\n(destabilized\nat $\\varepsilon=1$)", fontsize=8.0, color="#991B1B", fontweight="bold")
    ax1.set_xlim(-0.0083, 0.0046)
    ax1.set_ylim(0.958, 1.009)
    ax1.set_xlabel(r"$\mathrm{Re}(\lambda(\varepsilon))$")
    ax1.set_ylabel(r"$\mathrm{Im}(\lambda(\varepsilon))$")
    ax1.set_title(r"(a) Re-Entrant Hopf Arcs on $C_{4r} + \varepsilon(0 \to 4m)$")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, frameon=True, framealpha=0.95, fontsize=7.5)

    # Panel (b): Exact zero-float rational Sturm thresholds eps*(k, d) vs chord fraction d/k
    brackets = hopf["reentrant_hopf_exact_brackets"]
    fracs = [b["chord_d"] / b["k"] for b in brackets]
    mids = [0.5 * (b["eps_lo_float"] + b["eps_hi_float"]) for b in brackets]
    colors_map = {8: BLUE, 12: VERMILION, 16: PURPLE}
    markers_map = {8: "s", 12: "o", 16: "^"}

    ax2.axhline(1.0, color=VERMILION, ls="--", lw=1.2, label=r"Unit graph edge weight ($\varepsilon = 1$)")
    ax2.axhspan(0.45, 1.0, color="#FEF3C7", alpha=0.35, zorder=0)

    offsets = {
        (8, 4): (0.018, -0.055),
        (12, 4): (0.022, -0.020),
        (12, 8): (-0.115, -0.068),
        (16, 4): (-0.065, 0.035),
        (16, 8): (0.018, 0.022),
    }
    plotted_k = set()
    for b, fr, mid in zip(brackets, fracs, mids):
        k = b["k"]
        d = b["chord_d"]
        lbl = f"$C_{{{k}}}$ resonant ($4\\mid d$)" if k not in plotted_k else None
        plotted_k.add(k)
        ax2.scatter([fr], [mid], color=colors_map[k], marker=markers_map[k], s=68,
                    edgecolor="black", linewidth=0.7, zorder=5, label=lbl)
        dx, dy = offsets[(k, d)]
        ax2.text(fr + dx, mid + dy, f"$C_{{{k}}}(0\\!\\to\\!{d})$\n${mid:.4f}$", fontsize=7.7, color=SLATE)

    # Show C_16+(0->12) stays above unit weight (>1.0)
    ax2.scatter([12 / 16], [1.06], color=SLATE, marker="x", s=55, zorder=5, label=r"$C_{16}(0\!\to\!12)$: $\varepsilon^* > 1$ (RHP)")
    ax2.annotate(r"$C_{16}(0\!\to\!12)$" + "\n" + r"$\varepsilon^* > 1$", xy=(0.75, 1.06), xytext=(0.56, 1.035),
                 fontsize=7.6, color=SLATE, arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
    ax2.set_xlim(0.16, 0.84)
    ax2.set_ylim(0.46, 1.12)
    ax2.set_xlabel(r"Resonant Chord Ratio $d / k$ ($4 \mid d$, $4 \mid k$)")
    ax2.set_ylabel(r"Exact Sturm Critical Weight $\varepsilon^*(k, d)$")
    ax2.set_title(r"(b) Exact Rational Hopf Thresholds $\varepsilon^*(k, d)$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.17), ncol=2, frameon=True, framealpha=0.95, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(out_dir / "fig1_reentrant_hopf_trajectories.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig1_reentrant_hopf_trajectories.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2: Single-Chord Delta N_LHP Phase Matrix (k=4..12) + Exhaustive n=5 Census ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), gridspec_kw={"width_ratios": [1.15, 1.0]})

    ks = list(range(4, 13))
    ds = list(range(2, 12))
    mat = np.full((len(ks), len(ds)), np.nan)
    for r_idx, row in enumerate(hopf["single_chord_k4_to_k12"]):
        for ch in row["chords"]:
            c_idx = ch["d"] - 2
            mat[r_idx, c_idx] = ch["delta_lhp"]

    # Map values {-2, 0, +2} -> {0, 1, 2}
    idx_mat = np.full_like(mat, np.nan)
    idx_mat[mat == -2] = 0
    idx_mat[mat == 0] = 1
    idx_mat[mat == 2] = 2
    cmap = ListedColormap([GREEN, "#E5E7EB", VERMILION])
    cmap.set_bad(color="white")
    ax1.imshow(idx_mat, cmap=cmap, vmin=0, vmax=2, aspect="auto")

    for r_idx in range(len(ks)):
        for c_idx in range(len(ds)):
            val = mat[r_idx, c_idx]
            if not np.isnan(val):
                iv = int(val)
                txt = f"{iv:+d}" if iv != 0 else "0"
                fg = "white" if iv != 0 else "#4B5563"
                fw = "bold" if iv != 0 else "normal"
                ax1.text(c_idx, r_idx, txt, ha="center", va="center", color=fg, fontsize=8.3, fontweight=fw)

    ax1.set_xticks(range(len(ds)))
    ax1.set_xticklabels([str(d) for d in ds])
    ax1.set_yticks(range(len(ks)))
    ax1.set_yticklabels([f"$C_{{{k}}}$" for k in ks])
    ax1.set_xlabel(r"Single Added Chord Target $d$ in $C_k + (0 \to d)$")
    ax1.set_ylabel(r"Base Directed Cycle $C_k$")
    ax1.set_title(r"(a) Exact $\Delta N_{\mathrm{LHP}}$ Matrix ($k = 4 \dots 12$)")
    for spine in ax1.spines.values():
        spine.set_visible(True)
        spine.set_color("#D1D5DB")

    # Legend patches for panel (a)
    from matplotlib.patches import Patch
    ax1.legend(
        handles=[
            Patch(facecolor=GREEN, label=r"$\Delta = -2$ (Stabilizing)"),
            Patch(facecolor="#E5E7EB", edgecolor="#9CA3AF", label=r"$\Delta = 0$ (Invariant)"),
            Patch(facecolor=VERMILION, label=r"$\Delta = +2$ (Hopf Destabilizing)"),
        ],
        loc="upper right", fontsize=7.5, frameon=True, framealpha=0.95,
    )

    # Panel (b): Exhaustive n=5 chord-girth stabilization bar plate
    labels = [
        "$C_5$\n(girth 5, 5 edges)",
        "$C_5 + (0\\!\\to\\!4)$\n(girth-2 chord)",
        "$C_5 + (0\\!\\to\\!2)$\n(girth-4 chord)",
        "$C_5 + (0\\!\\to\\!3)$\n(girth-3 chord)",
        "All $\\geq 7$ edges\n(564,696 SC)",
    ]
    counts = [24, 120, 120, 0, 0]
    bar_cols = [VERMILION, ORANGE, ORANGE, GREEN, BLUE]
    y_pos = np.arange(len(labels))
    ax2.barh(y_pos, counts, color=bar_cols, edgecolor="black", linewidth=0.7, height=0.6)
    ax2.invert_yaxis()
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.2)
    ax2.set_xlim(0, 195)
    ax2.set_xlabel("Labeled Open-LHP Digraphs ($n = 5$)")
    ax2.set_title(r"(b) Exhaustive $n = 5$ Census ($264 / 565{,}080$ SC)")
    ax2.grid(axis="x", ls=":", alpha=0.5)
    annots = [
        "24 (1 class, $N_{\\mathrm{LHP}}=2$)",
        "120 (1 class, $N_{\\mathrm{LHP}}=2$)",
        "120 (1 class, $N_{\\mathrm{LHP}}=2$)",
        "0 (UNIQUELY RHP!)",
        "0 (all 564,696 RHP)",
    ]
    for y, c, a in zip(y_pos, counts, annots):
        fw = "bold" if "UNIQUELY" in a else "normal"
        col = GREEN if "UNIQUELY" in a else SLATE
        ax2.text(c + 4, y, a, va="center", fontsize=8.0, fontweight=fw, color=col)

    fig.tight_layout()
    fig.savefig(out_dir / "fig2_chord_phase_and_n5_census.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig2_chord_phase_and_n5_census.pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Generated Paper 1 figures in {out_dir}")


def make_paper2_figures(out_dir: pathlib.Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    ff = json.loads((DATA / "finite_field_m2_m3_exact.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel (a): m=2 exact gap (|S_0| - |S_a|) / p across all 26 primes p <= 101
    m2 = ff["m2_all_26_primes"]
    ps_3 = [r["p"] for r in m2 if r["p_mod_4"] == 3]
    g1_3 = [r["gap_rk1"] / r["p"] for r in m2 if r["p_mod_4"] == 3]
    g2_3 = [r["gap_rk2"] / r["p"] for r in m2 if r["p_mod_4"] == 3]

    ps_1 = [r["p"] for r in m2 if r["p_mod_4"] == 1]
    g1_1 = [r["gap_rk1"] / r["p"] for r in m2 if r["p_mod_4"] == 1]
    g2_1 = [r["gap_rk2"] / r["p"] for r in m2 if r["p_mod_4"] == 1]

    ax1.axhline(0.0, color="black", lw=1.0, ls="-")
    ax1.axhspan(-1.6, 0.0, color="#FDE8E8", alpha=0.55, zorder=0)
    ax1.plot(ps_3, g1_3, "o-", color=VERMILION, ms=5, lw=1.6, label=r"$p \equiv 3\;(\mathrm{mod}\;4)$, $t=1$: $-(p+1)/p < 0$")
    ax1.plot(ps_3, g2_3, "o--", color=ORANGE, ms=4.5, lw=1.3, label=r"$p \equiv 3\;(\mathrm{mod}\;4)$, $t=2$: $+1 > 0$")
    ax1.plot(ps_1, g1_1, "s--", color=SKY, ms=4.5, lw=1.3, label=r"$p \equiv 1\;(\mathrm{mod}\;4)$, $t=1$: $+(p-1)/p > 0$")
    ax1.plot(ps_1, g2_1, "s-", color=BLUE, ms=5, lw=1.6, label=r"$p \equiv 1\;(\mathrm{mod}\;4)$, $t=2$: $-1 < 0$")
    ax1.scatter([2, 2], [-0.5, 0.0], color=GREEN, marker="D", s=48, edgecolor="black", zorder=6, label=r"$p = 2$: $t=1$ ($-0.5$), $t=2$ ($0$)")

    ax1.set_xlim(0, 105)
    ax1.set_ylim(-1.55, 1.35)
    ax1.set_xlabel(r"Prime Modulus $p$ (all $26$ primes $p \leq 101$)")
    ax1.set_ylabel(r"Normalized Gap $(|S_0(2,t,\mathbb{F}_p)| - |S_a(2,t,\mathbb{F}_p)|)/p$")
    ax1.set_title(r"(a) $m = 2$ Quadratic-Reciprocity Dichotomy")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=2, frameon=True, fontsize=7.6)

    # Panel (b): m=3 normalized gaps (|S_0| - |S_a|) / p^2 for p in {2, 3, 5, 7}
    m3 = ff["m3_exhaustive_p2_to_p7"]
    x = np.arange(len(m3))
    w = 0.25
    g1 = [r["gap_rk1"] / (r["p"] ** 2) for r in m3]
    g2 = [r["gap_rk2"] / (r["p"] ** 2) for r in m3]
    g3 = [r["gap_rk3"] / (r["p"] ** 2) for r in m3]

    ax2.axhline(0.0, color="black", lw=1.0)
    ax2.axhspan(-1.35, 0.0, color="#FDE8E8", alpha=0.45, zorder=0)
    b1 = ax2.bar(x - w, g1, width=w, color=ORANGE, edgecolor="black", linewidth=0.6, label=r"Rank $t=1$: $-1/p^2 < 0$ (all $p$)")
    b2 = ax2.bar(x, g2, width=w, color=VERMILION, edgecolor="black", linewidth=0.6, label=r"Rank $t=2$: $-1$ (odd $p$), $+1$ ($p=2$)")
    b3 = ax2.bar(x + w, g3, width=w, color=BLUE, edgecolor="black", linewidth=0.6, label=r"Rank $t=3$: $+1$ (odd $p$), $-1$ ($p=2$)")

    ax2.annotate("Char-2\ninversion!", xy=(0.0, 1.02), xytext=(0.45, 1.15),
                 fontsize=7.8, fontweight="bold", color="#991B1B",
                 arrowprops=dict(arrowstyle="->", color="#991B1B", lw=0.9))

    ax2.set_xticks(x)
    ax2.set_xticklabels([f"$p = {r['p']}$\n($\\equiv {r['p_mod_4']}$)" if r["p"] > 2 else "$p = 2$\n(char 2)" for r in m3])
    ax2.set_ylim(-1.32, 1.42)
    ax2.set_ylabel(r"Normalized Gap $(|S_0(3,t,\mathbb{F}_p)| - |S_a(3,t,\mathbb{F}_p)|)/p^2$")
    ax2.set_title(r"(b) $m = 3$ ($p\;\mathrm{mod}\;4$)-Invariance & Char-2 Flip")
    ax2.grid(axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, frameon=True, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(out_dir / "fig1_m2_m3_trace_rank_dichotomy.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig1_m2_m3_trace_rank_dichotomy.pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Generated Paper 2 figures in {out_dir}")


def main() -> None:
    make_paper1_figures(ROOT / "papers" / "digraph-block-laplacian" / "figures")
    make_paper2_figures(ROOT / "papers" / "finite-field-trace-rank" / "figures")


if __name__ == "__main__":
    main()
