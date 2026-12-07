#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate three publication-grade AMS figures (PDF + 300 DPI PNG) from verified data."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1(series: list[dict]) -> None:
    sub = [r for r in series if 80 <= r["n"] <= 300]
    ns = np.array([r["n"] for r in sub])
    d_bare = np.array([r["bare"] - 2 * r["n"] for r in sub])
    d_p3 = np.array([r["ub3"] - 2 * r["n"] for r in sub])
    d_p4 = np.array([r["ub4"] - 2 * r["n"] for r in sub])
    d_p5 = np.array([r["ub5"] - 2 * r["n"] for r in sub])
    d_p6 = np.array([r["ub6"] - 2 * r["n"] for r in sub])

    fig, ax = plt.subplots(figsize=(6.8, 4.05))
    ax.axhspan(-42, 0, color="#eef5fb", alpha=0.88, zorder=0, label="Unconditionally impossible ($< 2n$)")
    ax.axhline(0, color="#1f2937", lw=1.1, ls="--", zorder=2)

    ax.plot(ns, d_bare, color="#991b1b", lw=1.45, label=r"Bare $\sum_{p \leq n}\lceil n/p\rceil - 2n$ (breaks at $n=137$)")
    ax.plot(ns, d_p3, color="#d97706", lw=1.35, label=r"$P_3=\{2,3,5\}$ ($W_3=1/30$; kills $\leq 166$)")
    ax.plot(ns, d_p4, color="#0d9488", lw=1.35, label=r"$P_4=\{2,3,5,7\}$ ($W_4=15/210$; kills $210$)")
    ax.plot(ns, d_p5, color="#1d4ed8", lw=1.6, label=r"$P_5=\{2,\dots,11\}$ ($W_5=235/2310$; 6-kernel $\leq 232$)")
    ax.plot(ns, d_p6, color="#6d28d9", lw=1.3, ls="-.", label=r"$P_6=\{2,\dots,13\}$ ($W_6=3917/30030$; oracles $\leq 271$)")

    annotations = [
        (137, 0, "n=137\n(bare=2n)", (-34, 16), "#991b1b"),
        (166, -1, "n=166\n(P3)", (-22, -46), "#b45309"),
        (210, -1, "n=210\n(E4+187=419)", (-42, -52), "#0f766e"),
        (232, -1, "n=232\n(6-kernel)", (4, -46), "#1d4ed8"),
        (271, -1, "n=271\n(P6)", (4, -34), "#6d28d9"),
    ]
    for x, y, txt, ofs, col in annotations:
        ax.scatter([x], [y], color=col, s=24, zorder=5)
        ax.annotate(
            txt, xy=(x, y), xytext=ofs, textcoords="offset points",
            fontsize=7.5, color=col, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=col, alpha=0.88, lw=0.6),
            arrowprops=dict(arrowstyle="->", color=col, lw=0.8, shrinkA=0, shrinkB=2),
        )

    ax.set_xlim(80, 300)
    ax.set_ylim(-32, 54)
    ax.set_xlabel(r"Interval length $n$")
    ax.set_ylabel(r"Upper-bound surplus $\mathrm{UB}_k(n) - 2n$")
    ax.set_title(r"Erdős Problem #689: CRT Cyclic-Window Primorial-Waste Obstruction Staircase")
    ax.grid(True, ls=":", alpha=0.45)
    ax.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.94, edgecolor="#cbd5e1")
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_erdos689_primorial_staircase.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_erdos689_primorial_staircase.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2(records: list[list[int]]) -> None:
    xs_lean = [max(1, r[0]) for r in records if r[1] <= 1508]
    ys_lean = [r[2] for r in records if r[1] <= 1508]
    xs_poly = [r[0] for r in records if r[1] > 1508]
    ys_poly = [r[2] for r in records if r[1] > 1508]

    grid = np.logspace(0, 5, 400)
    bc_env = 2.0 * math.sqrt(2.0) * (grid ** 0.25) + 1.0

    fig, ax = plt.subplots(figsize=(6.8, 3.65))
    ax.plot(grid, bc_env, color="#1d4ed8", lw=1.6, ls="--", label=r"Constructive Bambah–Chowla bound $2\sqrt{2}\,N^{1/4}+1$")
    ax.scatter(xs_lean, ys_lean, color="#0f766e", s=44, zorder=5, label=r"6-kernel Lean certified record gaps ($N \leq 1{,}508$)")
    ax.scatter(xs_poly, ys_poly, color="#b91c1c", marker="D", s=42, zorder=5, label=r"6-engine polyglot verified record gaps ($N \leq 100{,}000$)")

    all_x = [max(1, r[0]) for r in records]
    all_y = [r[2] for r in records]
    ax.step(all_x, all_y, where="post", color="#64748b", lw=1.0, alpha=0.65, zorder=3)

    ann_specs = [
        (records[3], (10, -24)),
        (records[9], (-18, -32)),
        (records[10], (-84, 20)),
        (records[14], (-30, -48)),
    ]
    for (a, b, g), (dx, dy) in ann_specs:
        ax.annotate(
            f"[{a:,}, {b:,}]\ngap={g}",
            xy=(max(1, a), g),
            xytext=(dx, dy),
            textcoords="offset points",
            fontsize=7.4,
            color="#111827",
            bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#94a3b8", alpha=0.9, lw=0.6),
            arrowprops=dict(arrowstyle="->", color="#475569", lw=0.75, shrinkA=0, shrinkB=3),
        )

    ax.set_xscale("log")
    ax.set_xlim(1, 130000)
    ax.set_ylim(0, 56)
    ax.set_xlabel(r"Left endpoint $a_k$ (log scale; $a_0=0$ plotted at $1$)")
    ax.set_ylabel(r"Consecutive gap $a_{k+1} - a_k$")
    ax.set_title(r"Erdős Problem #222: Sums-of-Two-Squares Record Gaps vs. Bambah–Chowla Bound")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_erdos222_record_gaps.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_erdos222_record_gaps.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 3.45), gridspec_kw={"width_ratios": [1.05, 1.0]})

    labels = ["Pending\n(unreviewed)", "Known\n(settled)", "Confirmed\nOpen", "Misstated\n(loophole)", "Step\n(sub-goal)", "Warmup"]
    pts = [759348, 307200, 139966, 93865, 90802, 193]
    colors = ["#dc2626", "#d97706", "#059669", "#7c3aed", "#475569", "#94a3b8"]
    y_pos = np.arange(len(labels))
    bars = ax1.barh(y_pos, [p / 1000.0 for p in pts], color=colors, edgecolor="#1f2937", linewidth=0.5)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=8.0)
    ax1.invert_yaxis()
    ax1.set_xlabel("Points (thousands)")
    ax1.set_title("Live LTS Ledger (49,570 rows; 1.39M pts)", fontsize=9.5)
    ax1.set_xlim(0, 970)
    for bar, p in zip(bars, pts):
        pct = 100.0 * p / 1391374.0
        ax1.text(bar.get_width() + 12, bar.get_y() + bar.get_height() / 2, f"{pct:.1f}%", va="center", fontsize=7.6)
    ax1.grid(axis="x", ls=":", alpha=0.45)

    handles = ["#1 @faddat", "#3 @AndrewG179", "#7 @kent234535", "#11 @Interne52105110", "#14 @pankajarm", "#17 @bigdegenenergy", "#23 @cdev9"]
    zpts = [115134, 57725, 38509, 28562, 22403, 16961, 12064]
    y2 = np.arange(len(handles))
    bars2 = ax2.barh(y2, [p / 1000.0 for p in zpts], color="#b91c1c", alpha=0.88, edgecolor="#1f2937", linewidth=0.5)
    ax2.set_yticks(y2)
    ax2.set_yticklabels(handles, fontsize=7.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Points (thousands)")
    ax2.set_title("Top-25 Zero-Open Leaders (291.4k)", fontsize=9.2)
    ax2.set_xlim(0, 148)
    for bar, p in zip(bars2, zpts):
        ax2.text(bar.get_width() + 2.2, bar.get_y() + bar.get_height() / 2, f"{p/1000:.1f}k", va="center", fontsize=7.6)
    ax2.grid(axis="x", ls=":", alpha=0.45)

    fig.tight_layout(w_pad=1.8)
    fig.savefig(FIG_DIR / "fig3_live_census_and_wave6.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig3_live_census_and_wave6.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    data = json.loads((RESULTS_DIR / "erdos689_series.json").read_text(encoding="utf-8"))
    make_fig1(data["series"])
    make_fig2(data["erdos222"]["records"])
    make_fig3()
    print("Generated all 3 figures (PDF + PNG) in", FIG_DIR)


if __name__ == "__main__":
    main()
