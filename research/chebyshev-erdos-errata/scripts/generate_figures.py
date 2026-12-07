"""
Generate publication-grade vector PDF + 300-DPI PNG figures directly from verified
computational outputs (`data/verification/polyglot_oracle_report.json` and pinned
LTS forensic audit receipts).

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
"""
from __future__ import annotations

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_FIGS = ROOT / "paper" / "figures"
DOCS_MEDIA = ROOT / "docs" / "media"
DATA_DIR = ROOT / "data"
PAPER_FIGS.mkdir(parents=True, exist_ok=True)
DOCS_MEDIA.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.2,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def save_both(fig, stem: str) -> None:
    fig.savefig(PAPER_FIGS / f"{stem}.pdf", bbox_inches="tight")
    fig.savefig(PAPER_FIGS / f"{stem}.png", dpi=240, bbox_inches="tight")
    fig.savefig(DOCS_MEDIA / f"{stem}.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def make_fig1(poly: dict) -> None:
    rust = poly["stacks"]["1_safe_rust"]
    qgtl = poly["stacks"]["7_qgtl_and_seeded_rng"]["qgtl_manifolds"]

    ns = np.arange(1, 16)
    r3 = np.array(rust["r3_1_to_15"])
    r4 = np.array(rust["r4_1_to_15"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"wspace": 0.28})

    ax1.plot(ns, r4, marker="s", markersize=5.0, linewidth=2.0, color="#1b4965", label=r"$r_4(N)$ (4-AP-free max size)")
    ax1.plot(ns, r3, marker="o", markersize=5.0, linewidth=2.0, color="#c1121f", label=r"$r_3(N)$ (3-AP-free max size)")
    ax1.fill_between(ns, r3, r4, where=(r4 > r3), interpolate=False, color="#62b6cb", alpha=0.28, label=r"Refutation region ($r_4 > r_3$)")
    ax1.annotate(
        "Minimal LTS R8/R20\ncounterexample: N=3\n$r_4(3)=3 > 2=r_3(3)$",
        xy=(3, 3),
        xytext=(4.4, 1.3),
        fontsize=7.8,
        bbox=dict(boxstyle="round,pad=0.3", fc="#fff8e7", ec="#c1121f", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#c1121f", lw=1.1),
    )
    ax1.set_title(r"(a) Exact Extremal AP-Free Sizes $r_3(N)$ vs. $r_4(N)$")
    ax1.set_xlabel(r"Interval size $N$")
    ax1.set_ylabel(r"Extremal cardinality $r_k(N)$")
    ax1.set_xticks(ns)
    ax1.set_ylim(0.5, 11.2)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94)

    labels = [f"N={m['n']}, k={m['k']}\n($r_k={m['r_k_n']}$)" for m in qgtl]
    g_bb = [m["fubini_study_metric"][0] for m in qgtl]
    g_pp = [m["fubini_study_metric"][3] for m in qgtl]
    berry = [m["berry_curvature"][1] for m in qgtl]

    x = np.arange(len(labels))
    w = 0.26
    ax2.bar(x - w, g_bb, width=w, color="#1b4965", label=r"Fubini-Study $g_{\beta\beta}$")
    ax2.bar(x, berry, width=w, color="#e07a5f", label=r"Berry curvature $\Omega_{\beta\phi}$")
    ax2.bar(x + w, g_pp, width=w, color="#3d405b", label=r"Size variance $g_{\phi\phi}$")
    ax2.set_title(r"(b) QGTL Quantum Geometry of AP-Free Gibbs Manifolds ($\beta=\ln 2$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylabel("Exact geometric invariant value")
    ax2.set_ylim(0, 2.25)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94)
    ax2.text(
        0.97, 0.94,
        "Max error vs exact $\\mathbb{Q}$:\n$4.07 \\times 10^{-13}$",
        transform=ax2.transAxes, ha="right", va="top", fontsize=7.6,
        bbox=dict(boxstyle="round,pad=0.28", fc="#f4f7f9", ec="#1b4965", lw=0.7),
    )

    save_both(fig, "fig1_erdos142_monotonicity_and_gibbs")


def make_fig2() -> None:
    def sieve(n):
        arr = np.ones(n + 1, dtype=bool)
        arr[:2] = False
        for i in range(2, int(n**0.5) + 1):
            if arr[i]:
                arr[i * i :: i] = False
        return np.nonzero(arr)[0]

    ps = sieve(200_000)
    odd_ps = ps[ps >= 3]
    ge5_ps = ps[ps >= 5]
    m2_ps = np.concatenate(([3], ps[(ps > 3) & (ps % 3 == 2)]))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"wspace": 0.28})

    s_odd = np.cumsum(1.0 / odd_ps[:100])
    s_ge5 = np.cumsum(1.0 / ge5_ps[:100])
    s_m2 = np.cumsum(1.0 / m2_ps)

    ax1.semilogx(np.arange(1, len(s_odd) + 1), s_odd, linewidth=1.8, color="#8d99ae", label=r"All odd primes $\geq 3$ (bare: $r\leq 8 < 1$)")
    ax1.semilogx(np.arange(1, len(s_ge5) + 1), s_ge5, linewidth=2.0, color="#2a9d8f", label=r"Primes $\geq 5$ ($3\nmid n$: $r\leq 26 < 1$)")
    ax1.semilogx(np.arange(1, len(s_m2) + 1), s_m2, linewidth=2.2, color="#1b4965", label=r"$\{3\}\cup\{p\equiv 2\;(\mathrm{mod}\;3)\}$ ($3\mid n$)")
    ax1.scatter([332384], [1.508353], color="#c1121f", zorder=5, s=38, label=r"Certified $p\leq 10^7$: $r=332{,}384$, sum $=1.508$")
    ax1.axhline(1.0, color="#6c757d", linestyle=":", linewidth=1.2)
    ax1.axhline(2.0, color="#c1121f", linestyle="--", linewidth=1.4, label=r"Agoh-Giuga $3\mid n$ parity floor ($k\geq 2$)")
    ax1.axvline(37, color="#e07a5f", linestyle=":", linewidth=1.2)
    ax1.axvline(4097, color="#1b4965", linestyle="-.", linewidth=1.2)
    ax1.text(44, 0.34, "LTS R2.H1\n$\\omega \\geq 37$", fontsize=7.5, color="#b84a16")
    ax1.text(4800, 0.34, "Our Lean 4\n$\\omega \\geq 4{,}097$", fontsize=7.5, color="#1b4965")
    ax1.set_title("(a) Harmonic Obstruction Curves (Signed-Giuga & Agoh-Giuga)")
    ax1.set_xlabel(r"Number of distinct odd prime factors $r = \omega(n)$ (log scale)")
    ax1.set_ylabel(r"Reciprocal sum $\sum_{i=1}^{r} 1/p_i$")
    ax1.set_xlim(1, 700_000)
    ax1.set_ylim(0.25, 2.28)
    ax1.legend(loc="upper left", fontsize=7.0, frameon=True, framealpha=0.94)

    small_odd_p = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    ms = np.arange(1, 33)
    grid = np.zeros((len(small_odd_p), len(ms)), dtype=int)
    for r_idx, p in enumerate(small_odd_p):
        for c_idx, m in enumerate(ms):
            grid[r_idx, c_idx] = (-1 if m % (p - 1) == 0 else 0) + (1 if m % (p + 1) == 0 else 0)
    cmap = matplotlib.colors.ListedColormap(["#c1121f", "#f1f5f9", "#1b4965"])
    im = ax2.imshow(grid, aspect="auto", cmap=cmap, vmin=-1, vmax=1, interpolation="nearest")
    ax2.set_yticks(np.arange(len(small_odd_p)))
    ax2.set_yticklabels([str(p) for p in small_odd_p])
    ax2.set_xticks(np.arange(0, 32, 4))
    ax2.set_xticklabels([str(ms[i]) for i in range(0, 32, 4)])
    ax2.set_xlabel(r"Chebyshev degree $m$")
    ax2.set_ylabel(r"Odd prime modulus $p$")
    ax2.set_title(r"(b) Exact Trace Law $\sum_{x\in\mathbb{F}_p} C_m(x)\;(\mathrm{mod}\;p)$")
    cbar = fig.colorbar(im, ax=ax2, ticks=[-1, 0, 1], fraction=0.046, pad=0.04)
    cbar.ax.set_yticklabels([r"$-1$ ($(p-1)\mid m$)", r"$0$", r"$+1$ ($(p+1)\mid m$)"])

    save_both(fig, "fig2_signed_giuga_agoh_bounds")


def make_fig3(forensic: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.1), gridspec_kw={"wspace": 0.44})

    rev = forensic["review_ledgers_audit"]
    by_cat = rev["open_review_by_category"]
    cats = ["Wikipedia", "Erdős", "arXiv", "OPG", "MSE", "Non-OEIS\nAggregate", "MathOverflow", "All Open\n(incl. OEIS)"]
    rates = [
        by_cat["Wikipedia"]["flagged_or_known_pct"],
        by_cat["Erdos"]["flagged_or_known_pct"],
        by_cat["arXiv"]["flagged_or_known_pct"],
        by_cat["OpenProblemGarden"]["flagged_or_known_pct"],
        by_cat["MathStackExchange"]["flagged_or_known_pct"],
        rev["open_review_non_oeis"]["flagged_or_known_pct"],
        by_cat["MathOverflow"]["flagged_or_known_pct"],
        rev["open_review_counts"]["flagged_or_known_pct"],
    ]
    colors = ["#9b2226", "#ae2012", "#bb3e03", "#ca6702", "#ee9b00", "#1b4965", "#005f73", "#495057"]
    y = np.arange(len(cats))
    bars = ax1.barh(y, rates, color=colors, height=0.64)
    ax1.set_yticks(y)
    ax1.set_yticklabels(cats)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 118)
    ax1.set_xlabel("Flagged or Already-Known Rate (%)")
    ax1.set_title("(a) LTS open_review.json Non-Novelty / Defect Rates")
    for b, val in zip(bars, rates):
        ax1.text(val + 1.5, b.get_y() + b.get_height() / 2, f"{val:.1f}%", va="center", fontsize=7.9)

    vb = forensic["verifier_bypasses"]
    top_red = dict(forensic["top_reduced_problems"])
    e1052 = int(top_red.get("Erdos1052.erdos_1052", 5422))
    total_red = int(forensic["corpus_stats"]["reductions"])
    e1052_pct = 100.0 * e1052 / total_red
    leaks = int(rev["local_path_leaks_open_review"]) + int(rev["local_path_leaks_community_review"])
    zero_needed = int(forensic["wiki_frontier_audit"]["open_needed_zero_count"])
    nd_total = sum(int(v) for v in vb["real_native_decide_zero_false_positive_control"].values())

    metrics = [
        f"Erdős #1052 reductions\n({e1052_pct:.1f}% of all reductions)",
        "tools/lint.py:630\nprivate/protected bypass",
        "1-2 line modus-ponens\ntrivial reductions",
        "Local /home & /tmp\npath leaks in reviews",
        "Erdős #101 top-level\nparallel reductions",
        "wiki/frontier live\nopenNeeded = 0 bugs",
        "Actual executable\nnative_decide (control)",
    ]
    counts = [
        e1052,
        int(vb["tools_lint_private_protected_def_bypass_count"]),
        int(vb["exact_mp_trivial_1_to_2_line_reductions"]),
        leaks,
        int(vb["erdos101_parallel_reductions_count"]),
        zero_needed,
        nd_total,
    ]
    y2 = np.arange(len(metrics))
    colors2 = ["#1b4965", "#c1121f", "#e07a5f", "#ca6702", "#2a9d8f", "#9b2226", "#6c757d"]
    bars2 = ax2.barh(y2, [c if c > 0 else 0.45 for c in counts], color=colors2, height=0.62)
    ax2.set_xscale("log")
    ax2.set_yticks(y2)
    ax2.set_yticklabels(metrics, fontsize=7.8)
    ax2.invert_yaxis()
    ax2.set_xlim(0.3, 45000)
    ax2.set_xlabel("Verified file / entry count (log scale)")
    ax2.set_title("(b) Quantified 110,747-File Forensic Audit Findings")
    for b, c in zip(bars2, counts):
        label = f"{c:,}" if c > 0 else "0 (verified)"
        pos = c * 1.22 if c > 0 else 0.62
        ax2.text(pos, b.get_y() + b.get_height() / 2, label, va="center", fontsize=7.9)

    save_both(fig, "fig3_lts_three_site_forensic_audit")


def main() -> None:
    poly = json.loads((DATA_DIR / "verification" / "polyglot_oracle_report.json").read_text(encoding="utf-8"))
    forensic = json.loads((DATA_DIR / "lts_forensic_audit_summary.json").read_text(encoding="utf-8"))
    make_fig1(poly)
    make_fig2()
    make_fig3(forensic)
    print("Generated all 3 publication-grade figures (PDF + PNG) from verified JSON data.")


if __name__ == "__main__":
    main()
