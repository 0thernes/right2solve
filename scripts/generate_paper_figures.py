# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

"""Generate publication-grade vector PDF and 300-DPI PNG figures for paper/main.tex.

Reads strictly from canonical verified datasets in data/*.json (zero hand-typed numbers)
and cross-checks ORMEC arithmetic against scripts/verify_scoring_oracle.py.
"""

from __future__ import annotations

import json
import math
import re
import sys
from pathlib import Path
from typing import Any

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.verify_scoring_oracle import compute_entity_scores, ormec1000  # noqa: E402

DATA_DIR = REPO_ROOT / "data"
FIG_DIR = REPO_ROOT / "paper" / "figures"

CRIMSON = "#9B111E"
CRIMSON_LIGHT = "#DC2626"
CRIMSON_PALE = "#FEE2E2"
NAVY = "#1E3A8A"
BLUE = "#2563EB"
EMERALD = "#047857"
EMERALD_PALE = "#D1FAE5"
AMBER = "#B45309"
AMBER_LIGHT = "#D97706"
SLATE_DARK = "#1E293B"
SLATE_MID = "#475569"
SLATE_LIGHT = "#94A3B8"
SLATE_PALE = "#E2E8F0"
TEAL = "#0F766E"


def configure_matplotlib() -> None:
    mpl.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["DejaVu Serif", "Times New Roman", "Computer Modern Roman"],
            "mathtext.fontset": "cm",
            "font.size": 9.0,
            "axes.titlesize": 10.0,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.0,
            "axes.labelcolor": SLATE_DARK,
            "axes.edgecolor": SLATE_MID,
            "axes.linewidth": 0.8,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "xtick.color": SLATE_DARK,
            "ytick.color": SLATE_DARK,
            "legend.fontsize": 7.8,
            "legend.frameon": True,
            "legend.facecolor": "#FFFFFF",
            "legend.edgecolor": SLATE_PALE,
            "grid.color": "#CBD5E1",
            "grid.linewidth": 0.55,
            "grid.alpha": 0.65,
            "figure.facecolor": "#FFFFFF",
            "axes.facecolor": "#FFFFFF",
            "savefig.facecolor": "#FFFFFF",
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "text.color": SLATE_DARK,
        }
    )


def load_json(name: str) -> dict[str, Any]:
    return json.loads((DATA_DIR / name).read_text(encoding="utf-8"))


def save_dual(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.10)
    fig.savefig(png_path, format="png", dpi=300, bbox_inches="tight", pad_inches=0.10)
    plt.close(fig)
    print(f"Wrote {pdf_path.relative_to(REPO_ROOT)} and {png_path.relative_to(REPO_ROOT)}")


def build_fig1_ormec_composite_dec5(scorecard: dict[str, Any]) -> None:
    """Superseded Dec 5 fig1 (kept for audit continuity; writes *_dec5 files)."""
    entities = scorecard["entities"]
    scores_by_id = {e["id"]: compute_entity_scores(e) for e in entities}
    stored = {s["entity_id"]: s for s in scorecard["scores"]}
    for eid, sc in scores_by_id.items():
        assert ormec1000(sc, 30, 30, 25, 15) == stored[eid]["ormec1000"]

    selected_ids = [
        "othernes", "marcusbuffett", "jleguina", "ivillar", "Genbox",
        "xor2k", "Volkopat", "coracle-us", "tatashbar", "AndrewG179",
    ]
    labels_map = {
        "othernes": "0thernes (Solo Corpus)",
        "marcusbuffett": "marcusbuffett (#1 Pts)",
        "jleguina": "jleguina (#3 Pts / #1 Wiki)",
        "ivillar": "ivillar (#5 Pts)",
        "Genbox": "Genbox (#2 Pts)",
        "xor2k": "xor2k (#4 Pts)",
        "Volkopat": "Volkopat (#7 Pts)",
        "coracle-us": "coracle-us (#2 Research)",
        "tatashbar": "tatashbar (#1 Research)",
        "AndrewG179": "AndrewG179 (#9 Pts, 0 Conf.)",
    }

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.4, 4.7), gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    fig.subplots_adjust(wspace=0.28)

    y_pos = np.arange(len(selected_ids))[::-1]
    c_asoi = np.array([scores_by_id[i]["asoi"] * 0.030 for i in selected_ids])
    c_fvtai = np.array([scores_by_id[i]["fvtai"] * 0.030 for i in selected_ids])
    c_rsei = np.array([scores_by_id[i]["rsei"] * 0.025 for i in selected_ids])
    c_rcti = np.array([scores_by_id[i]["rcti"] * 0.015 for i in selected_ids])
    totals = c_asoi + c_fvtai + c_rsei + c_rcti

    bar_h = 0.62
    ax1.barh(y_pos, c_asoi, height=bar_h, color=CRIMSON, label="0.30 ASOI (Scholarly/Fidelity)")
    ax1.barh(y_pos, c_fvtai, left=c_asoi, height=bar_h, color=NAVY, label="0.30 FVTAI (Formal/TCB)")
    ax1.barh(y_pos, c_rsei, left=c_asoi + c_fvtai, height=bar_h, color=EMERALD, label="0.25 RSEI (Provenance/RSE)")
    ax1.barh(y_pos, c_rcti, left=c_asoi + c_fvtai + c_rsei, height=bar_h, color=AMBER_LIGHT, label="0.15 RCTI (Raw Speed)")

    top_lts = max(ormec1000(scores_by_id[i], 30, 30, 25, 15) / 1000.0 for i in scores_by_id if i != "othernes")
    three_x = 3.0 * top_lts
    ax1.axvline(three_x, color=SLATE_MID, linestyle="--", linewidth=0.95, zorder=1)
    ax1.text(
        three_x - 1.2, 4.6, f"3x LTS #1\n({three_x:.2f})", ha="right", va="center",
        fontsize=7.3, color=SLATE_MID,
        bbox=dict(boxstyle="round,pad=0.2", fc="#FFFFFF", ec=SLATE_PALE, lw=0.6),
    )

    for idx, (yp, eid) in enumerate(zip(y_pos, selected_ids)):
        tot_exact = stored[eid]["ormec1000"] / 1000.0
        tot_hun = (stored[eid]["ormec1000"] + 5) // 10
        tot_str = f"{tot_hun // 100}.{tot_hun % 100:02d}"
        ax1.text(
            tot_exact + 1.1, yp, tot_str, va="center", ha="left", fontsize=8.0,
            fontweight="bold" if idx == 0 else "normal",
            color=CRIMSON if idx == 0 else SLATE_DARK,
        )

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([labels_map[i] for i in selected_ids])
    ax1.get_yticklabels()[0].set_fontweight("bold")
    ax1.get_yticklabels()[0].set_color(CRIMSON)
    ax1.set_xlim(0, 96)
    ax1.set_xlabel("Standard Baseline ORMEC Score (0–100 scale; weights 30/30/25/15)")
    ax1.set_title("(a) Entity-Blind ORMEC Pillar Decomposition", pad=9)
    ax1.grid(axis="x", linestyle=":")
    ax1.set_axisbelow(True)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="lower right", fontsize=7.1, framealpha=0.95, borderpad=0.45, handlelength=1.2)

    wc_vals = np.arange(0, 101)
    oth = scores_by_id["othernes"]
    jleg = scores_by_id["jleguina"]
    marcus = scores_by_id["marcusbuffett"]

    oth_worst = ((100 - wc_vals) * oth["fvtai"] + wc_vals * oth["rcti"]) / 1000.0
    jleg_worst = ((100 - wc_vals) * jleg["fvtai"] + wc_vals * jleg["rcti"]) / 1000.0
    oth_qual = (30 * oth["asoi"] + 30 * oth["fvtai"] + 25 * oth["rsei"]) / 85.0
    marcus_qual = (30 * marcus["asoi"] + 30 * marcus["fvtai"] + 25 * marcus["rsei"]) / 85.0
    oth_ray = ((100 - wc_vals) * oth_qual + wc_vals * oth["rcti"]) / 1000.0
    marcus_ray = ((100 - wc_vals) * marcus_qual + wc_vals * marcus["rcti"]) / 1000.0

    ax2.axvspan(0, 50, color=EMERALD_PALE, alpha=0.42, zorder=0)
    ax2.axvspan(51, 100, color=CRIMSON_PALE, alpha=0.28, zorder=0)
    ax2.axvline(50, color=EMERALD, linestyle="--", linewidth=1.0, zorder=2)
    ax2.axvline(15, color=SLATE_LIGHT, linestyle=":", linewidth=0.9, zorder=2)

    ax2.plot(wc_vals, oth_worst, color=CRIMSON, linewidth=2.0, label="0thernes (worst-case edge 0/100−wC/0/wC)")
    ax2.plot(wc_vals, jleg_worst, color=NAVY, linewidth=2.0, label="jleguina (worst-case edge)")
    ax2.plot(wc_vals, oth_ray, color=CRIMSON_LIGHT, linewidth=1.25, linestyle="--", label="0thernes (proportional 30:30:25 ray)")
    ax2.plot(wc_vals, marcus_ray, color=AMBER, linewidth=1.25, linestyle="--", label="marcusbuffett (proportional ray)")

    oth_base = ormec1000(oth, 30, 30, 25, 15) / 1000.0
    marcus_base = ormec1000(marcus, 30, 30, 25, 15) / 1000.0
    oth_pure = oth["rcti"] / 10.0
    jleg_pure = jleg["rcti"] / 10.0
    diff_50 = float(oth_worst[50] - jleg_worst[50])
    diff_51 = float(oth_worst[51] - jleg_worst[51])

    ax2.scatter([15, 100], [oth_base, oth_pure], color=CRIMSON, s=34, zorder=5)
    ax2.scatter([15], [marcus_base], color=AMBER, s=34, zorder=5)
    ax2.scatter([50], [float(oth_worst[50])], color=EMERALD, s=36, zorder=6, edgecolor="#FFFFFF", linewidth=0.7)
    ax2.scatter([51, 100], [float(jleg_worst[51]), jleg_pure], color=NAVY, s=36, zorder=6, edgecolor="#FFFFFF", linewidth=0.7)

    simplex_le50 = math.comb(103, 3) - math.comb(52, 3)
    ax2.text(24.5, 106.5, f"Lean-Proved Dominance\n(wC <= 50: {simplex_le50:,} vectors)", ha="center", va="top", fontsize=7.0, fontweight="bold", color=EMERALD)
    ax2.text(76.5, 106.5, "Honest Speed Reversal\n(wC >= 51: LTS can win)", ha="center", va="top", fontsize=7.0, fontweight="bold", color=CRIMSON)
    ax2.annotate(
        f"Sharp flip:\nwC=50 ({diff_50:+.2f})\nwC=51 ({diff_51:+.2f})", xy=(50.0, float(oth_worst[50])), xytext=(11.5, 48.0),
        fontsize=7.1, color=SLATE_DARK, arrowprops=dict(arrowstyle="->", color=SLATE_DARK, lw=0.85, shrinkB=4),
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFFFFF", ec=SLATE_MID, lw=0.65),
    )
    ax2.annotate(
        f"jleguina {jleg_pure:.1f}\nvs 0thernes {oth_pure:.1f}", xy=(99.5, jleg_pure), xytext=(64.0, 77.0),
        fontsize=7.2, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85),
        bbox=dict(boxstyle="round,pad=0.2", fc="#FFFFFF", ec=SLATE_PALE, lw=0.6),
    )
    ax2.annotate(
        f"Baseline wC=15%\n({oth_base:.2f} vs {marcus_base:.2f})", xy=(15.0, oth_base), xytext=(22.0, 81.5),
        fontsize=6.8, color=SLATE_MID, arrowprops=dict(arrowstyle="->", color=SLATE_MID, lw=0.7),
    )

    ax2.set_xlim(0, 103)
    ax2.set_ylim(0, 109)
    ax2.set_xlabel("Throughput Weight wC (%)")
    ax2.set_ylabel("Composite ORMEC Score (0–100)")
    ax2.set_title("(b) Simplex Dominance & Sharp wC=51 Crossing", pad=9)
    ax2.grid(True, linestyle=":")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="lower left", fontsize=6.7, framealpha=0.94, borderpad=0.35, handlelength=1.4)

    save_dual(fig, "fig1_ormec_composite_dec5")


LIVE_SNAPSHOT = DATA_DIR / "snapshots" / "lts_live_2026-12-09.json"


def _fmt_int(v: int) -> str:
    return f"{v:,}"


def build_fig1_ormec_composite(snap: dict[str, Any]) -> None:
    """Dec 9 contrast figure: 0thernes vs the live LTS top 10 and vs all of LTS combined.

    Reads only data/snapshots/lts_live_2026-12-09.json and re-derives every ORMEC value
    with scripts/verify_scoring_oracle.py so the figure cannot drift from the oracle.
    Live points, local repo counts and the self-authored ORMEC rubric stay in separate
    panels (Rules R5-R6); nothing is summed across them.
    """
    top10 = snap["top10"]
    live0 = snap["othernes_live"]
    lts = snap["lts_all"]
    survey = snap["othernes_repo_survey"]
    ormec = {e["id"]: e for e in snap["ormec"]["entities"]}
    for e in ormec.values():
        for key_in, key_out in (("inputs", "ormec_low"), ("inputs_low", "ormec_low"), ("inputs_high", "ormec_high")):
            if key_in in e:
                assert ormec1000(compute_entity_scores(e[key_in]), 30, 30, 25, 15) == e[key_out], e["id"]

    fig, axes = plt.subplots(2, 2, figsize=(13.2, 9.6), gridspec_kw={"height_ratios": [1.0, 1.0]})
    fig.subplots_adjust(wspace=0.42, hspace=0.42, top=0.93)
    (ax_a, ax_b), (ax_c, ax_d) = axes

    names = [f"@{r['handle']} (#{r['rank']})" for r in top10] + ["@0thernes"]
    y = np.arange(len(names))[::-1]
    lts_color = [NAVY if i else BLUE for i in range(len(top10))]

    # (a) live points
    pts = [r["points"] for r in top10] + [live0["points"]]
    ax_a.barh(y, pts, height=0.62, color=lts_color + [CRIMSON])
    for yp, v in zip(y[:-1], pts[:-1]):
        ax_a.text(v + 1200, yp, _fmt_int(v), va="center", fontsize=7.6)
    ax_a.text(1200, y[-1], f"0 pts · {live0['merged_prs']} merged PR, no proof score", va="center",
              fontsize=7.6, color=CRIMSON, fontweight="bold")
    ax_a.set_yticks(y)
    ax_a.set_yticklabels(names)
    ax_a.get_yticklabels()[-1].set_color(CRIMSON)
    ax_a.get_yticklabels()[-1].set_fontweight("bold")
    ax_a.set_xlim(0, max(pts) * 1.2)
    ax_a.xaxis.set_major_formatter(mpl.ticker.FuncFormatter(lambda v, _: f"{int(v / 1000)}k"))
    ax_a.set_xlabel("Live LTS points (merged, Lean-checked)")
    ax_a.set_title("(a) Live leaderboard: top 10 vs 0thernes", pad=8)
    ax_a.grid(axis="x", linestyle=":")
    ax_a.set_axisbelow(True)

    # (b) Lean proofs checked on LTS, split proofs vs refutations
    solved = np.array([r["lean_proofs_solved"] for r in top10] + [live0["lean_proofs_checked"]])
    refuted = np.array([r["refuted"] for r in top10] + [0])
    ax_b.barh(y, solved - refuted, height=0.62, color=lts_color + [CRIMSON], label="Proofs")
    ax_b.barh(y, refuted, left=solved - refuted, height=0.62, color=AMBER_LIGHT, label="Refutations (disproofs)")
    for yp, v, rf in zip(y[:-1], solved[:-1], refuted[:-1]):
        ax_b.text(v + 40, yp, f"{_fmt_int(int(v))} ({100.0 * rf / v:.0f}% ref.)", va="center", fontsize=7.3)
    ax_b.text(40, y[-1], "0 checked on LTS", va="center", fontsize=7.6, color=CRIMSON, fontweight="bold")
    ax_b.set_yticks(y)
    ax_b.set_yticklabels(names)
    ax_b.get_yticklabels()[-1].set_color(CRIMSON)
    ax_b.set_xlim(0, solved.max() * 1.32)
    ax_b.set_xlabel("Lean proofs accepted by the LTS checker")
    ax_b.set_title("(b) Checked output: top 10 vs 0thernes", pad=8)
    ax_b.grid(axis="x", linestyle=":")
    ax_b.set_axisbelow(True)
    ax_b.legend(loc="lower right", fontsize=7.0)

    # (c) ORMEC-1000 composite at 30/30/25/15
    c_ids = ["othernes_dec5_claim", "othernes_dec9_remeasured"] + [r["handle"] for r in top10] + ["LTS_ALL"]
    c_labels = ["0thernes · Dec 5 claim", "0thernes · Dec 9 re-measured"] + [f"@{r['handle']}" for r in top10] + ["All of LTS as one entity"]
    yc = np.arange(len(c_ids))[::-1]
    for yp, cid in zip(yc, c_ids):
        e = ormec[cid]
        lo, hi = e["ormec_low"] / 1000.0, e["ormec_high"] / 1000.0
        col = CRIMSON if cid.startswith("othernes") else (TEAL if cid == "LTS_ALL" else NAVY)
        alpha = 0.45 if cid == "othernes_dec5_claim" else 1.0
        ax_c.barh(yp, lo, height=0.62, color=col, alpha=alpha)
        if hi > lo:
            ax_c.barh(yp, hi - lo, left=lo, height=0.62, color=col, alpha=0.25, hatch="////", edgecolor=col, linewidth=0)
            ax_c.text(hi + 1.0, yp, f"{lo:.1f}–{hi:.1f} (review data unknown)", va="center", fontsize=7.0, color=SLATE_MID)
        else:
            ax_c.text(lo + 1.0, yp, f"{lo:.2f}", va="center", fontsize=7.6,
                      fontweight="bold" if cid.startswith("othernes") else "normal")
    ax_c.set_yticks(yc)
    ax_c.set_yticklabels(c_labels)
    for i in (0, 1):
        ax_c.get_yticklabels()[i].set_color(CRIMSON)
    ax_c.set_xlim(0, 100)
    ax_c.set_xlabel("ORMEC-1000 composite (0–100; weights 30/30/25/15)")
    ax_c.set_title("(c) ORMEC rubric (authored by 0thernes)", pad=8)
    ax_c.grid(axis="x", linestyle=":")
    ax_c.set_axisbelow(True)
    ax_c.text(0.0, -0.2,
              "The rubric rewards DOIs, kernels and timestamps that LTS solvers are hard-coded to lack.\n"
              "Dec 9 re-measure uses the repo survey, and live LTS throughput (RCTI) of 0.",
              transform=ax_c.transAxes, fontsize=6.6, color=SLATE_MID, va="top")

    # (d) 0thernes vs all of LTS combined, log scale
    metrics = [
        ("People\ncontributing", 1, lts["contributors_ever_joined"]),
        ("Points\n(LTS: top-100 sum,\nlower bound)", live0["points"], lts["top100_points_sum"]),
        ("Lean proofs\nchecked on LTS", live0["lean_proofs_checked"], lts["lean_proofs_total"]),
        ("Open problems\nconfirmed solved\non LTS", 0, lts["open_problems_solved_confirmed"]),
        ("Lean decls in own\nrepos* vs LTS-\nchecked proofs", survey["theorem_lemma_decls_extended"], lts["lean_proofs_total"]),
    ]
    yd = np.arange(len(metrics))[::-1] * 1.0
    h = 0.36
    floor = 0.6
    for yp, (lbl, o_val, l_val) in zip(yd, metrics):
        ax_d.barh(yp + h / 2, max(o_val, floor), height=h, color=CRIMSON if o_val else "#FFFFFF", edgecolor=CRIMSON, linewidth=0.8)
        ax_d.barh(yp - h / 2, l_val, height=h, color=TEAL)
        ax_d.text(max(o_val, floor) * 1.25, yp + h / 2, _fmt_int(o_val), va="center", fontsize=7.2, color=CRIMSON, fontweight="bold")
        ax_d.text(l_val * 1.25, yp - h / 2, _fmt_int(l_val), va="center", fontsize=7.2, color=TEAL)
    ax_d.set_xscale("log")
    ax_d.set_xlim(floor, 4e7)
    ax_d.set_yticks(yd)
    ax_d.set_yticklabels([m[0] for m in metrics])
    ax_d.set_xlabel("Count (log scale; 0 drawn as an empty bar)")
    ax_d.set_title("(d) 0thernes vs all of LTS combined", pad=8)
    ax_d.grid(axis="x", linestyle=":")
    ax_d.set_axisbelow(True)
    from matplotlib.patches import Patch
    ax_d.legend(handles=[Patch(color=CRIMSON, label="0thernes"), Patch(color=TEAL, label="All of LTS")],
                loc="upper right", fontsize=7.0)
    gen_pct = 100.0 * survey["decls_in_7_template_generated_repos"] / survey["theorem_lemma_decls_extended"]
    ax_d.text(0.0, -0.2,
              f"*Regex count over {survey['public_repos']} public 0thernes repos, not kernel-checked; "
              f"{gen_pct:.0f}% sit in 7 template-generated repos.",
              transform=ax_d.transAxes, fontsize=6.6, color=SLATE_MID, va="top")

    for ax in (ax_a, ax_b, ax_c, ax_d):
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
    fig.suptitle(
        f"0thernes vs LefToSolve, live snapshot {snap['snapshot_utc'][:16].replace('T', ' ')} UTC  ·  "
        "independent audit, not peer reviewed  ·  live points, repo counts and ORMEC kept separate (R5–R6)",
        fontsize=9.0, y=0.985, color=SLATE_DARK)
    save_dual(fig, "fig1_ormec_composite")


def build_fig2_lts_noise_breakdown(scorecard: dict[str, Any]) -> None:
    lts = scorecard["lts_ledger"]
    outcomes = lts["outcomes"]
    total_pts = lts["total_points"]

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(12.4, 4.45), gridspec_kw={"width_ratios": [1.12, 1.25, 1.0]}
    )
    fig.subplots_adjust(wspace=0.56)

    cat_order = [
        ("pending", "Pending\n(unreviewed)", AMBER_LIGHT),
        ("known", "Already\nKnown", SLATE_MID),
        ("open", "Confirmed\nOpen", EMERALD),
        ("misstated", "Misstated /\nBogus", CRIMSON),
        ("step", "Step\nLeaves", BLUE),
        ("warmup", "Warmup", SLATE_LIGHT),
    ]
    pts = [outcomes[k]["points"] / 1000.0 for k, _, _ in cat_order]
    pcts = [outcomes[k]["points"] * 100.0 / total_pts for k, _, _ in cat_order]
    labels = [lbl for _, lbl, _ in cat_order]
    colors = [col for _, _, col in cat_order]
    y1 = np.arange(len(cat_order))[::-1]

    ax1.barh(y1, pts, height=0.62, color=colors, edgecolor="#FFFFFF", linewidth=0.5)
    for yp, val, pct, (k, _, _) in zip(y1, pts, pcts, cat_order):
        txt = f"{val:,.1f}k ({pct:.1f}%)" if val >= 1.0 else f"{outcomes[k]['points']} ({pct:.2f}%)"
        col = EMERALD if k == "open" else (CRIMSON if k == "misstated" else SLATE_DARK)
        fw = "bold" if k in ("open", "misstated", "pending") else "normal"
        ax1.text(val + 7.5, yp, txt, va="center", ha="left", fontsize=7.3, color=col, fontweight=fw)

    non_open_pct = (total_pts - outcomes["open"]["points"]) * 100.0 / total_pts
    ax1.text(
        0.97, 0.10,
        f"Non-confirmed-open:\n{total_pts - outcomes['open']['points']:,} pts ({non_open_pct:.2f}%)",
        transform=ax1.transAxes, ha="right", va="bottom", fontsize=7.3, fontweight="bold",
        color=CRIMSON, bbox=dict(boxstyle="round,pad=0.3", fc=CRIMSON_PALE, ec=CRIMSON, lw=0.7),
    )

    ax1.set_yticks(y1)
    ax1.set_yticklabels(labels, fontsize=7.6)
    ax1.set_xlim(0, 610)
    ax1.set_xlabel("Official LTS Points (thousands)")
    ax1.set_title(f"(a) {total_pts:,} Points by Outcome", pad=8)
    ax1.grid(axis="x", linestyle=":")
    ax1.set_axisbelow(True)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    prefixes_raw = lts["open_review_by_prefix"]
    keep = [p for p in prefixes_raw if p["total"] >= 48 and p["prefix"] != "other"]
    keep.sort(
        key=lambda x: ((x["known"] + x["flagged"]) / x["total"], x["flagged"] / x["total"]),
        reverse=True,
    )

    y2 = np.arange(len(keep))[::-1]
    conf_p = np.array([x["confirmed"] * 100.0 / x["total"] for x in keep])
    known_p = np.array([x["known"] * 100.0 / x["total"] for x in keep])
    flag_p = np.array([x["flagged"] * 100.0 / x["total"] for x in keep])
    p_labels = [f"{x['prefix']} (n={x['total']:,})" for x in keep]

    ax2.barh(y2, conf_p, height=0.62, color=EMERALD, label="Confirmed Open")
    ax2.barh(y2, known_p, left=conf_p, height=0.62, color=SLATE_LIGHT, label="Already Known")
    ax2.barh(y2, flag_p, left=conf_p + known_p, height=0.62, color=CRIMSON, label="Flagged Bogus")

    for yp, x in zip(y2, keep):
        nn = (x["known"] + x["flagged"]) * 100.0 / x["total"]
        ax2.text(
            101.8, yp, f"{nn:.1f}%", va="center", ha="left", fontsize=7.3,
            fontweight="bold" if nn >= 94.0 else "normal",
            color=CRIMSON if nn >= 94.0 else SLATE_DARK,
        )

    ax2.set_yticks(y2)
    ax2.set_yticklabels(p_labels, fontsize=7.4)
    ax2.set_xlim(0, 120)
    ax2.set_xticks([0, 25, 50, 75, 100])
    ax2.set_xlabel("Share (%)  [right = Non-Novel+Flagged]")
    open_review_total = sum(p["total"] for p in prefixes_raw)
    ax2.set_title(f"(b) open_review.json by Prefix (n={open_review_total:,})", pad=8)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(
        loc="lower center", bbox_to_anchor=(0.45, -0.27), ncol=3,
        fontsize=7.0, frameon=True, handlelength=1.0, columnspacing=0.9,
    )

    vel = lts["daily_velocity"]
    dates = [d["date"][5:].replace("11-", "Nov ").replace("12-", "Dec ") for d in vel]
    counts = np.array([d["count"] for d in vel])
    x3 = np.arange(len(dates))

    bar_cols = [CRIMSON if c >= 10000 else (NAVY if i < 5 else SLATE_MID) for i, c in enumerate(counts)]
    ax3.bar(x3, counts / 1000.0, width=0.66, color=bar_cols, alpha=0.88, edgecolor="#FFFFFF", linewidth=0.5)
    ax3.plot(x3, counts / 1000.0, color=SLATE_DARK, marker="o", markersize=3.5, linewidth=1.2)

    peak_idx = int(np.argmax(counts))
    trough_idx = peak_idx + int(np.argmin(counts[peak_idx:]))
    drop_pct = (1.0 - counts[trough_idx] / counts[peak_idx]) * 100.0
    trough_date_short = dates[trough_idx].replace("Dec 0", "Dec ").replace("Nov 0", "Nov ")

    ax3.annotate(
        f"Peak: {counts[peak_idx]:,}", xy=(peak_idx, counts[peak_idx] / 1000.0),
        xytext=(peak_idx + 1.5, 11.4), fontsize=7.3, fontweight="bold", color=CRIMSON,
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8),
    )
    ax3.annotate(
        f"{trough_date_short}: {counts[trough_idx]:,}\n(-{drop_pct:.1f}% vs peak)",
        xy=(trough_idx, counts[trough_idx] / 1000.0), xytext=(4.1, 5.6),
        fontsize=7.2, color=SLATE_DARK, arrowprops=dict(arrowstyle="->", color=SLATE_DARK, lw=0.8),
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFFFFF", ec=SLATE_MID, lw=0.6),
    )

    ax3.set_xticks(x3)
    ax3.set_xticklabels(dates, rotation=40, ha="right", fontsize=7.2)
    ax3.set_ylim(0, 12.6)
    ax3.set_ylabel("Merged PRs per Day (thousands)")
    ax3.set_title(f"(c) 9-Day Velocity Collapse ({lts['total_proofs']:,} PRs)", pad=8)
    ax3.grid(axis="y", linestyle=":")
    ax3.set_axisbelow(True)
    ax3.spines["top"].set_visible(False)
    ax3.spines["right"].set_visible(False)

    save_dual(fig, "fig2_lts_noise_breakdown")


def build_fig3_solver_signal_vs_noise(solvers: dict[str, Any], scorecard: dict[str, Any]) -> None:
    rows = solvers["rows"]
    assert len(rows) == 1237

    pts = np.array([r["official_points"] for r in rows], dtype=float)
    conf_open = np.array([r["confirmed_open"] for r in rows], dtype=float)
    conf_res = np.array([r["confirmed_research"] for r in rows], dtype=float)
    flag_pct = np.array([r["flagged_rate_bps"] / 100.0 for r in rows], dtype=float)
    by_handle = {r["handle"]: r for r in rows}
    oth_res = scorecard["othernes_summary"]["confirmed_external_resolutions"]

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.6, 4.75), gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    fig.subplots_adjust(wspace=0.26)

    cmap = mpl.colors.LinearSegmentedColormap.from_list(
        "defect_cmap", ["#0F766E", "#64748B", "#D97706", "#DC2626", "#7F1D1D"]
    )
    norm = mpl.colors.Normalize(vmin=0.0, vmax=75.0)
    sizes = 12.0 + 1.35 * np.minimum(flag_pct, 100.0)
    order = np.argsort(flag_pct)

    sc1 = ax1.scatter(
        pts[order] + 1.0, conf_open[order] + 1.0, c=flag_pct[order], cmap=cmap, norm=norm,
        s=sizes[order], alpha=0.72, edgecolors="#FFFFFF", linewidths=0.35, zorder=3,
    )

    def _fmt_pts(r: dict[str, Any]) -> str:
        return f"{r['official_points'] / 1000.0:.1f}k pts"

    def _fmt_flag(r: dict[str, Any]) -> str:
        bps = r["flagged_rate_bps"]
        return "0% flag" if bps == 0 else f"{bps / 100.0:.1f}% flag"

    ann_panel_a = [
        ("jleguina", (750, 430), f"jleguina\n({by_handle['jleguina']['confirmed_open']} OEIS, {_fmt_flag(by_handle['jleguina'])})", EMERALD),
        ("marcusbuffett", (2200, 18), f"marcusbuffett\n({_fmt_pts(by_handle['marcusbuffett'])}, {_fmt_flag(by_handle['marcusbuffett'])})", CRIMSON),
        ("Genbox", (850, 120), f"Genbox\n({_fmt_pts(by_handle['Genbox'])}, {_fmt_flag(by_handle['Genbox'])})", CRIMSON),
        ("max-otc", (165, 3.8), f"max-otc\n({_fmt_pts(by_handle['max-otc'])}, {_fmt_flag(by_handle['max-otc'])})", CRIMSON),
        ("AndrewG179", (3400, 1.95), f"AndrewG179\n({_fmt_pts(by_handle['AndrewG179'])}, {by_handle['AndrewG179']['confirmed_open']} conf.)", CRIMSON),
        ("coracle-us", (14, 110), f"coracle-us\n({by_handle['coracle-us']['confirmed_research']} res., {_fmt_flag(by_handle['coracle-us'])})", TEAL),
        ("tatashbar", (10, 18), f"tatashbar\n({by_handle['tatashbar']['confirmed_research']} res., {_fmt_flag(by_handle['tatashbar'])})", TEAL),
    ]
    for h, xytext, txt, col in ann_panel_a:
        r = by_handle[h]
        xpt, ypt = r["official_points"] + 1.0, r["confirmed_open"] + 1.0
        ax1.scatter([xpt], [ypt], s=58, facecolors="none", edgecolors=col, linewidths=1.3, zorder=5)
        ax1.annotate(
            txt, xy=(xpt, ypt), xytext=xytext, fontsize=6.9, color=col,
            fontweight="bold" if h in ("tatashbar", "coracle-us", "jleguina", "AndrewG179") else "normal",
            arrowprops=dict(arrowstyle="->", color=col, lw=0.75, shrinkA=1, shrinkB=4),
            bbox=dict(boxstyle="round,pad=0.18", fc="#FFFFFF", ec=SLATE_PALE, lw=0.55, alpha=0.94),
            zorder=6,
        )

    zero_conf_count = int(np.sum(conf_open == 0))
    ax1.text(
        0.025, 0.96, f"N = {len(rows):,} LTS solvers\n{zero_conf_count:,} ({zero_conf_count/len(rows)*100:.1f}%) have 0 confirmed open",
        transform=ax1.transAxes, ha="left", va="top", fontsize=7.3, color=SLATE_DARK,
        bbox=dict(boxstyle="round,pad=0.25", fc="#F8FAFC", ec=SLATE_LIGHT, lw=0.6),
    )

    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(0.75, 165000)
    ax1.set_ylim(0.72, 1150)
    ax1.xaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax1.set_xticks([1, 11, 101, 1001, 10001, 100001])
    ax1.set_xticklabels(["0", "10", "100", "1k", "10k", "100k"])
    ax1.set_yticks([1, 2, 11, 51, 101, 501])
    ax1.set_yticklabels(["0", "1", "10", "50", "100", "500"])
    ax1.set_xlabel("Official LTS Points (log scale, offset +1)")
    ax1.set_ylabel("Confirmed Open Solves (log scale, offset +1)")
    ax1.set_title(f"(a) All {len(rows):,} LTS Solvers: Points vs. Confirmed Solves", pad=9)
    ax1.grid(True, which="major", linestyle=":")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    rng = np.random.default_rng(20261205)
    jitter = rng.uniform(-0.22, 0.22, size=len(rows))
    for idx, r in enumerate(rows):
        if r["handle"] in ("tatashbar", "coracle-us", "marcusbuffett", "Mapika", "jleguina", "Genbox"):
            jitter[idx] = 0.0

    ax2.axvspan(5.4, 9.8, color=CRIMSON_PALE, alpha=0.25, zorder=0)
    ax2.axvline(5.4, color=CRIMSON, linestyle="--", linewidth=0.95, zorder=2)

    ax2.scatter(
        conf_res[order] + jitter[order], pts[order] + 1.0, c=flag_pct[order], cmap=cmap, norm=norm,
        s=sizes[order], alpha=0.72, edgecolors="#FFFFFF", linewidths=0.35, zorder=3,
    )

    ann_panel_b = [
        ("marcusbuffett", (1.35, 58000), f"marcusbuffett\n({by_handle['marcusbuffett']['confirmed_research']} res., {_fmt_pts(by_handle['marcusbuffett'])})", CRIMSON),
        ("Mapika", (1.15, 780), f"Mapika\n({by_handle['Mapika']['confirmed_research']} res., {_fmt_pts(by_handle['Mapika'])})", SLATE_DARK),
        ("coracle-us", (2.85, 12000), f"coracle-us (#{by_handle['coracle-us']['rank']})\n{by_handle['coracle-us']['confirmed_research']} res., {_fmt_flag(by_handle['coracle-us'])}", TEAL),
        ("tatashbar", (2.35, 65), f"tatashbar (#{by_handle['tatashbar']['rank']})\n{by_handle['tatashbar']['confirmed_research']} res., {_fmt_flag(by_handle['tatashbar'])}", TEAL),
        ("jleguina", (0.42, 18500), f"jleguina\n({by_handle['jleguina']['confirmed_research']} res.)", NAVY),
    ]
    for h, xytext, txt, col in ann_panel_b:
        r = by_handle[h]
        xpt, ypt = float(r["confirmed_research"]), float(r["official_points"]) + 1.0
        ax2.scatter([xpt], [ypt], s=55, facecolors="none", edgecolors=col, linewidths=1.2, zorder=5)
        ax2.annotate(
            txt, xy=(xpt, ypt), xytext=xytext, fontsize=6.9, color=col,
            fontweight="bold" if h in ("tatashbar", "coracle-us") else "normal",
            arrowprops=dict(arrowstyle="->", color=col, lw=0.75, shrinkA=1, shrinkB=4),
            bbox=dict(boxstyle="round,pad=0.18", fc="#FFFFFF", ec=SLATE_PALE, lw=0.55, alpha=0.94),
            zorder=6,
        )

    top25_res_sum = sum(r["confirmed_research"] for r in rows[:25])
    oth_summary = scorecard["othernes_summary"]
    oth_ormec_std = next(s["ormec1000"] for s in scorecard["scores"] if s["entity_id"] == "othernes") / 1000.0

    ax2.scatter([oth_res], [4500.0], marker="*", s=220, color=CRIMSON, edgecolors="#FFFFFF", linewidths=0.9, zorder=7)
    ax2.text(7.6, 29000.0, "Sovereign External\nReference", ha="center", va="center", fontsize=7.6, fontweight="bold", color=CRIMSON)
    ax2.text(
        7.6, 280.0,
        f"0thernes Corpus\n{oth_res} strict external resolutions\n(beats Top-25 sum: {top25_res_sum})\n0% flagged · {oth_summary['total_dois']} DOIs\n{oth_summary['independent_kernels']} kernels · {oth_ormec_std:.2f} ORMEC\n(LTS pts: N/A — external)",
        ha="center", va="center", fontsize=6.9, color=SLATE_DARK,
        bbox=dict(boxstyle="round,pad=0.32", fc="#FFFFFF", ec=CRIMSON, lw=0.85), zorder=6,
    )
    ax2.annotate("", xy=(oth_res, 3800.0), xytext=(7.8, 1250.0), arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9), zorder=6)

    ax2.set_yscale("log")
    ax2.set_xlim(-0.6, 9.8)
    ax2.set_ylim(0.75, 165000)
    ax2.set_xticks([0, 1, 2, 3, 4, 9])
    ax2.set_xticklabels(["0", "1", "2", "3", "4", "9\n(0thernes)"])
    ax2.yaxis.set_minor_locator(mpl.ticker.NullLocator())
    ax2.set_yticks([1, 11, 101, 1001, 10001, 100001])
    ax2.set_yticklabels(["0", "10", "100", "1k", "10k", "100k"])
    ax2.set_xlabel("Confirmed Research-Paper Resolutions (Non-OEIS / Non-Forum)")
    ax2.set_ylabel("Official LTS Points (log scale, offset +1)")
    ax2.set_title("(b) Research Signal vs. LTS Rank (+ 0thernes Anchor)", pad=9)
    ax2.grid(True, which="major", linestyle=":")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    cbar = fig.colorbar(sc1, ax=[ax1, ax2], orientation="horizontal", fraction=0.046, pad=0.22, aspect=42)
    cbar.set_label("Flagged Bogus / Misstated Defect Rate (% of Reviewed; marker size scales with defect rate)", fontsize=8.0)
    cbar.set_ticks([0, 15, 30, 45, 60, 75])
    cbar.set_ticklabels(["0%", "15%", "30%", "45%", "60%", "75%+"])

    save_dual(fig, "fig3_solver_signal_vs_noise")


def build_fig4_rule_r7_dual_audit(audit: dict[str, Any], wf: dict[str, Any], solvers: dict[str, Any]) -> None:
    classes = ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"]
    mf_counts = np.array([sum(1 for f in audit["findings"] if f["domain"] == "math_formal" and f["r7_class"] == c) for c in classes])
    cw_counts = np.array([sum(1 for f in audit["findings"] if f["domain"] == "cyber_web" and f["r7_class"] == c) for c in classes])
    mf_total = int(mf_counts.sum())
    cw_total = int(cw_counts.sum())
    audit_total = int(audit["total"])
    assert mf_total == 32 and cw_total == 20 and mf_total + cw_total == audit_total

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.6, 4.65), gridspec_kw={"width_ratios": [0.95, 1.25]}
    )
    fig.subplots_adjust(wspace=0.46)

    y1 = np.arange(len(classes))[::-1]
    ax1.barh(y1, mf_counts, height=0.64, color=CRIMSON, label=f"Domain I: Math / Formal / Governance ({mf_total})")
    ax1.barh(y1, cw_counts, left=mf_counts, height=0.64, color=NAVY, label=f"Domain II: Cyber / SRE / Web ({cw_total})")

    for yp, mf, cw in zip(y1, mf_counts, cw_counts):
        ax1.text(mf / 2.0, yp, str(mf), ha="center", va="center", fontsize=7.5, color="#FFFFFF", fontweight="bold")
        ax1.text(mf + cw / 2.0, yp, str(cw), ha="center", va="center", fontsize=7.5, color="#FFFFFF", fontweight="bold")
        ax1.text(mf + cw + 0.18, yp, f"= {mf+cw}", ha="left", va="center", fontsize=7.8, color=SLATE_DARK, fontweight="bold")

    ax1.set_yticks(y1)
    ax1.set_yticklabels([c.capitalize() for c in classes], fontsize=8.0)
    ax1.set_xlim(0, 8.4)
    ax1.set_xticks(range(0, 9))
    ax1.set_xlabel(f"Strictly Unique Single-Class Findings (Total = {audit_total})")
    ax1.set_title("(a) Dual 10-Class Rule R7 Forensic Breakdown", pad=9)
    ax1.grid(axis="x", linestyle=":")
    ax1.set_axisbelow(True)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="lower center", bbox_to_anchor=(0.48, -0.25), ncol=1, fontsize=7.3, frameon=True)

    routes_by_key = {f"{r['origin'].replace('https://', '')}{r['path']}": r for r in wf["routes"]}
    r2s_explorer_b = (DATA_DIR / "explorer.json").stat().st_size
    r2s_scorecard_b = (DATA_DIR / "scorecard.json").stat().st_size
    r2s_audit_b = (DATA_DIR / "audit.json").stat().st_size
    r2s_sectxt_b = (REPO_ROOT / "web" / "public" / ".well-known" / "security.txt").stat().st_size
    page50_b = len(json.dumps({
        "view": "table", "total": solvers["total"], "page": 1, "limit": 50,
        "rows": solvers["rows"][:50],
    }, separators=(",", ":")).encode("utf-8"))

    cw05 = next(f for f in audit["findings"] if f["id"] == "CW-05")
    m_solved = re.search(r"(\d+\.\d+)\s*MB\s*/api/solved", cw05["title"])
    if not m_solved:
        raise RuntimeError("Failed to parse /api/solved payload MiB from CW-05 in data/audit.json")
    lts_solved_mib = float(m_solved.group(1))

    sitemap_r = routes_by_key["lefttosolve.com/sitemap.xml"]
    stats_r = routes_by_key["lefttosolve.com/api/stats"]
    contrib_r = routes_by_key["lefttosolve.com/contributors"]
    home_r = routes_by_key["lefttosolve.com/"]
    sec404_r = routes_by_key["lefttosolve.com/.well-known/security.txt"]
    wiki_r = routes_by_key["wiki.lefttosolve.com/"]

    entries = [
        ("LTS /api/solved (unpaginated)", lts_solved_mib * 1024.0, CRIMSON, f"{lts_solved_mib:.2f} MiB (CW-05)"),
        ("LTS /sitemap.xml", sitemap_r["payload_bytes"] / 1024.0, CRIMSON, f"{sitemap_r['payload_bytes']/(1024*1024):.2f} MiB · {sitemap_r['total_ms']/1000:.1f}s"),
        ("LTS /api/stats", stats_r["payload_bytes"] / 1024.0, CRIMSON, f"{stats_r['payload_bytes']/(1024*1024):.2f} MiB · {stats_r['total_ms']/1000:.1f}s"),
        ("LTS /contributors (HTML)", contrib_r["payload_bytes"] / 1024.0, AMBER_LIGHT, f"{contrib_r['payload_bytes']/1024:.0f} KiB · {contrib_r['total_ms']/1000:.1f}s"),
        ("LTS / (homepage HTML)", home_r["payload_bytes"] / 1024.0, AMBER_LIGHT, f"{home_r['payload_bytes']/1024:.0f} KiB · {home_r['total_ms']/1000:.1f}s"),
        ("LTS /security.txt (HTTP 404)", sec404_r["payload_bytes"] / 1024.0, CRIMSON, f"{sec404_r['payload_bytes']/1024:.1f} KiB 404 · {sec404_r['total_ms']/1000:.1f}s"),
        ("R2S /api/explorer (A37 <65 KiB)", r2s_explorer_b / 1024.0, EMERALD, f"{r2s_explorer_b/1024:.1f} KiB"),
        ("R2S /api/scorecard (A37 <45 KiB)", r2s_scorecard_b / 1024.0, EMERALD, f"{r2s_scorecard_b/1024:.1f} KiB"),
        ("R2S /api/audit (A37 <55 KiB)", r2s_audit_b / 1024.0, EMERALD, f"{r2s_audit_b/1024:.1f} KiB"),
        ("R2S /api/solvers (p=1, n=50)", page50_b / 1024.0, EMERALD, f"{page50_b/1024:.1f} KiB"),
        ("LTS wiki / (lean shell, credit)", wiki_r["payload_bytes"] / 1024.0, TEAL, f"{wiki_r['payload_bytes']/1024:.1f} KiB · {wiki_r['total_ms']/1000:.1f}s"),
        ("R2S /security.txt (HTTP 200)", r2s_sectxt_b / 1024.0, EMERALD, f"{r2s_sectxt_b} B (200)"),
    ]

    y2 = np.arange(len(entries))[::-1]
    ax2.barh(y2, [e[1] for e in entries], height=0.64, color=[e[2] for e in entries], edgecolor="#FFFFFF", linewidth=0.5)

    ax2.axvline(65.0, color=EMERALD, linestyle="--", linewidth=0.95, zorder=1)
    for yp, (_, kb, col, tag) in zip(y2, entries):
        ax2.text(
            kb * 1.25, yp, tag, va="center", ha="left", fontsize=7.0,
            color=col if col in (CRIMSON, EMERALD, TEAL) else SLATE_DARK,
            fontweight="bold" if col in (CRIMSON, EMERALD, TEAL) else "normal",
            bbox=dict(boxstyle="square,pad=0.08", fc="#FFFFFF", ec="none", alpha=0.86),
            zorder=4,
        )

    ax2.annotate(
        "R2S Max API Budget\n(65 KiB ceiling)",
        xy=(65.0, 0.0), xytext=(360.0, 0.15),
        fontsize=7.0, fontweight="bold", color=EMERALD, ha="left", va="center",
        arrowprops=dict(arrowstyle="->", color=EMERALD, lw=0.85),
        bbox=dict(boxstyle="round,pad=0.22", fc=EMERALD_PALE, ec=EMERALD, lw=0.6),
        zorder=5,
    )

    ax2.set_xscale("log")
    ax2.set_xlim(0.15, 480000)
    ax2.set_xticks([0.25, 1, 10, 100, 1024, 16384])
    ax2.set_xticklabels(["0.25", "1", "10", "100", "1 MiB", "16 MiB"])
    ax2.set_yticks(y2)
    ax2.set_yticklabels([e[0] for e in entries], fontsize=7.2)
    ax2.set_xlabel("Response Payload Size (KiB, log scale; LTS shows passive total latency)")
    ax2.set_title("(b) Endpoint Payload Budgets & Passive Latency Profile", pad=9)
    ax2.grid(axis="x", which="major", linestyle=":")
    ax2.set_axisbelow(True)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    handles = [
        mpl.patches.Patch(color=CRIMSON, label="LTS Heavy / 404 Route"),
        mpl.patches.Patch(color=AMBER_LIGHT, label="LTS Flagship HTML Page"),
        mpl.patches.Patch(color=TEAL, label="LTS Wiki (Lean Strength)"),
        mpl.patches.Patch(color=EMERALD, label="R2S Bounded Artifact/API"),
    ]
    ax2.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.45, -0.28), ncol=2, fontsize=7.0, frameon=True, handlelength=1.0, columnspacing=1.0)

    save_dual(fig, "fig4_rule_r7_dual_audit")


def main() -> int:
    configure_matplotlib()
    scorecard = load_json("scorecard.json")
    solvers = load_json("solvers.json")
    audit = load_json("audit.json")
    wf = load_json("web_forensics_baseline.json")

    only = set(sys.argv[1:])  # e.g. `python scripts/generate_paper_figures.py fig1`
    if not only or "fig1" in only:
        build_fig1_ormec_composite(json.loads(LIVE_SNAPSHOT.read_text(encoding="utf-8")))
    if "fig1_dec5" in only:
        build_fig1_ormec_composite_dec5(scorecard)
    if not only or "fig2" in only:
        build_fig2_lts_noise_breakdown(scorecard)
    if not only or "fig3" in only:
        build_fig3_solver_signal_vs_noise(solvers, scorecard)
    if not only or "fig4" in only:
        build_fig4_rule_r7_dual_audit(audit, wf, solvers)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
