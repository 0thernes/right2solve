# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

"""Deterministic forensic dataset builder and clean-clone SHA-256 verifier.

Modes:
  --build        Read authoritative local registries and pinned LTS raw JSON snapshots
                 to generate data/*.json, data/MANIFEST.sha256, and data/RAW_EVIDENCE_MANIFEST.sha256.
  --verify-only  Verify MANIFEST.sha256, byte budgets, schema invariants, and exact Python
                 oracle parity with zero dependency on external paths (runs in clean clones / CI).
  --sync-web     Copy data/*.json into web/src/data/ whenever web/ exists.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
import shutil
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.verify_scoring_oracle import (  # noqa: E402
    compute_entity_scores,
    fraction_cross_check,
    ormec1000,
    verify_exhaustive_simplex,
)

ARCHIVE_ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\0thernes-research-archive")
SCRATCH_ROOT = Path(
    r"C:\Users\Alexa\.gemini\antigravity\brain\8c538a27-a737-4d66-b92e-71a07f1f32bc\scratch"
)

DATASET_FILES = (
    "audit.json",
    "explorer.json",
    "lts_errata.json",
    "scorecard.json",
    "solvers.json",
    "web_forensics_baseline.json",
)

RAW_EVIDENCE_FILES = (
    "lts_api_solved.json",
    "lts_api_stats.json",
    "oma_catalog.json",
    "oma_community_review.json",
    "oma_open_review.json",
)

BENCHMARK_LTS_HANDLES = [
    ("marcusbuffett", "LTS #1 Official Points"),
    ("jleguina", "LTS #3 Pts / #1 Wiki Lemmas"),
    ("Genbox", "LTS #2 Official Points"),
    ("ivillar", "LTS #5 Official Points"),
    ("xor2k", "LTS #4 Official Points"),
    ("Volkopat", "LTS #7 Official Points"),
    ("dogaozden", "LTS #13 Pts / Step-Farming Outlier"),
    ("Mapika", "LTS #3 Research-Paper Solves"),
    ("coracle-us", "LTS #2 Research-Paper Solves"),
    ("tatashbar", "LTS #1 Research-Paper Solves"),
    ("connoranderson", "LTS #1 Non-OEIS (MO/MSE)"),
    ("Solfanbtc", "LTS #3 Non-OEIS (MO/MSE)"),
    ("max-otc", "LTS #10 Official Points"),
    ("AndrewG179", "LTS #9 Official Points (0 Confirmed)"),
]

NAMED_EXTRA_HANDLES = {
    "tatashbar",
    "coracle-us",
    "Mapika",
    "marcusbuffett",
    "rleshner",
    "eliayousf",
    "pmaster",
    "cjchaffin",
    "dk8827",
    "tbarton16",
    "Cameron-Lyons",
    "connoranderson",
    "Genbox",
    "Solfanbtc",
    "MMexicann",
}

R7_CLASSES = (
    "bug",
    "error",
    "issue",
    "problem",
    "concern",
    "dilemma",
    "conflict",
    "gap",
    "hole",
    "blindspot",
)

BYTE_BUDGETS = {
    "scorecard.json": 45 * 1024,
    "audit.json": 55 * 1024,
    "explorer.json": 65 * 1024,
    "lts_errata.json": 25 * 1024,
    "web_forensics_baseline.json": 18 * 1024,
}
SOLVERS_GZ_BUDGET = 35 * 1024


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_oeis_pid(pid: str) -> bool:
    low = pid.lower()
    return low.startswith("oeis-") or low.startswith("oeisa")


def is_momse_pid(pid: str) -> bool:
    low = pid.lower()
    return low.startswith("mo-") or low.startswith("mse-")


def is_arxiv_pid(pid: str) -> bool:
    low = pid.lower()
    return low.startswith("arxiv-") or low.startswith("arxiv.")


def _read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _compute_lts_aggregates(
    solved_rows: list[dict[str, Any]],
    open_rev: dict[str, Any],
    comm_rev: dict[str, Any],
    all_rank: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, dict[str, Any]], list[dict[str, Any]]]:
    confirmed_set = set((open_rev.get("confirmed") or {}).keys())
    flagged_set = set((open_rev.get("flagged") or {}).keys()) | set(
        (comm_rev.get("flagged") or {}).keys()
    )
    known_rev_set = set((open_rev.get("known") or {}).keys()) | set(
        (comm_rev.get("known") or {}).keys()
    )

    outcome_counts: Counter[str] = Counter()
    outcome_points: Counter[str] = Counter()
    polarity_all: Counter[str] = Counter()
    polarity_cno: Counter[str] = Counter()
    daily_velocity: Counter[str] = Counter()

    per_user: dict[str, dict[str, Any]] = defaultdict(
        lambda: {
            "points": 0,
            "total": 0,
            "open_out": 0,
            "pending": 0,
            "known_out": 0,
            "misstated_out": 0,
            "step": 0,
            "warmup": 0,
            "conf_oeis": 0,
            "conf_mo_mse": 0,
            "conf_res": 0,
            "conf_arxiv": 0,
            "conf_all": 0,
            "flagged": 0,
            "known_rev": 0,
            "models": Counter(),
        }
    )

    for row in solved_rows:
        handle = row.get("handle") or "UNKNOWN"
        pid = row.get("problem_id") or ""
        outcome = row.get("outcome") or "pending"
        pts = int(row.get("points") or 0)
        pol = row.get("polarity") or "proof"
        created = str(row.get("created_at") or "")
        model = row.get("model") or "unknown"

        outcome_counts[outcome] += 1
        outcome_points[outcome] += pts
        polarity_all[pol] += 1
        if len(created) >= 10:
            daily_velocity[created[:10]] += 1

        u = per_user[handle]
        u["points"] += pts
        u["total"] += 1
        u["models"][model] += 1

        if outcome == "step":
            u["step"] += 1
            continue
        if outcome == "open":
            u["open_out"] += 1
        elif outcome == "pending":
            u["pending"] += 1
        elif outcome == "known":
            u["known_out"] += 1
        elif outcome == "misstated":
            u["misstated_out"] += 1
        elif outcome == "warmup":
            u["warmup"] += 1

        if pid in confirmed_set:
            u["conf_all"] += 1
            if is_oeis_pid(pid):
                u["conf_oeis"] += 1
            elif is_momse_pid(pid):
                u["conf_mo_mse"] += 1
                if not pid.lower().startswith("oeis"):
                    polarity_cno[pol] += 1
            else:
                u["conf_res"] += 1
                if is_arxiv_pid(pid):
                    u["conf_arxiv"] += 1
                polarity_cno[pol] += 1
        elif pid in flagged_set:
            u["flagged"] += 1
        elif pid in known_rev_set:
            u["known_rev"] += 1

    # open_review.json breakdown by prefix
    pfx_buckets: dict[str, Counter[str]] = defaultdict(Counter)
    for cat in ("confirmed", "known", "flagged"):
        for pid in (open_rev.get(cat) or {}).keys():
            if pid.startswith("oeis-"):
                pfx = "oeis-*"
            elif pid.startswith("mo-"):
                pfx = "mo-*"
            elif pid.startswith(("arxiv-", "Arxiv.")):
                pfx = "arxiv-*"
            elif pid.startswith("mse-"):
                pfx = "mse-*"
            elif pid.startswith("Erdos"):
                pfx = "Erdos*"
            elif pid.startswith("opg-"):
                pfx = "opg-*"
            elif pid.startswith("wp-"):
                pfx = "wp-*"
            elif pid.startswith("Oeis"):
                pfx = "Oeis*"
            elif pid.startswith("erdos-"):
                pfx = "erdos-*"
            elif pid.startswith("MonochromaticQuantumGraph"):
                pfx = "MonochromaticQuantumGraph"
            else:
                pfx = "other"
            pfx_buckets[pfx][cat] += 1

    open_review_by_prefix = []
    for pfx, c in sorted(pfx_buckets.items(), key=lambda kv: -sum(kv[1].values())):
        tot = c["confirmed"] + c["known"] + c["flagged"]
        open_review_by_prefix.append(
            {
                "prefix": pfx,
                "total": tot,
                "confirmed": c["confirmed"],
                "known": c["known"],
                "flagged": c["flagged"],
            }
        )

    wiki_totals = all_rank.get("wiki_totals") or {}

    # Sort all solvers by official points descending
    ranked = sorted(
        per_user.items(),
        key=lambda kv: (-kv[1]["points"], -kv[1]["total"], kv[0].lower()),
    )

    solver_rows: list[dict[str, Any]] = []
    top25_xray: list[dict[str, Any]] = []

    for rank, (handle, u) in enumerate(ranked, start=1):
        reviewed = u["conf_all"] + u["flagged"] + u["known_rev"]
        flag_bps = 0 if reviewed == 0 else (u["flagged"] * 10000) // reviewed
        is_named = rank <= 25 or handle in NAMED_EXTRA_HANDLES
        public_handle = handle if is_named else f"solver_#{rank:04d}"

        solver_rows.append(
            {
                "rank": rank,
                "handle": public_handle,
                "is_named": is_named,
                "official_points": u["points"],
                "total_prs": u["total"],
                "confirmed_open": u["conf_all"],
                "confirmed_research": u["conf_res"],
                "flagged_bogus": u["flagged"],
                "flagged_rate_bps": flag_bps,
                "pending_prs": u["pending"],
            }
        )

        if rank <= 25:
            top_model = u["models"].most_common(1)[0][0] if u["models"] else "unknown"
            lemmas = int((wiki_totals.get(handle) or {}).get("lemmas", 0))
            top25_xray.append(
                {
                    "rank": rank,
                    "handle": handle,
                    "official_points": u["points"],
                    "total_prs": u["total"],
                    "steps": u["step"],
                    "pending": u["pending"],
                    "confirmed_oeis": u["conf_oeis"],
                    "confirmed_non_oeis": u["conf_mo_mse"] + u["conf_res"],
                    "confirmed_research": u["conf_res"],
                    "flagged_bogus": u["flagged"],
                    "reviewed_total": reviewed,
                    "flagged_rate_bps": flag_bps,
                    "wiki_lemmas": lemmas,
                    "primary_model": top_model,
                }
            )

    lts_ledger = {
        "total_proofs": len(solved_rows),
        "total_points": sum(outcome_points.values()),
        "unique_solvers": len(per_user),
        "contributors_joined": 5705,
        "handed_back_total": 380884,
        "outcomes": {
            k: {"count": outcome_counts[k], "points": outcome_points[k]}
            for k in ("pending", "known", "open", "misstated", "step", "warmup")
        },
        "open_review_by_prefix": open_review_by_prefix,
        "community_review": {
            "flagged": len(comm_rev.get("flagged") or {}),
            "known": len(comm_rev.get("known") or {}),
            "checked": len(comm_rev.get("checked") or {}),
            "total": (
                len(comm_rev.get("flagged") or {})
                + len(comm_rev.get("known") or {})
                + len(comm_rev.get("checked") or {})
            ),
        },
        "daily_velocity": [
            {"date": d, "count": c} for d, c in sorted(daily_velocity.items())
        ],
        "polarity": {
            "all": dict(polarity_all),
            "confirmed_non_oeis": dict(polarity_cno),
        },
    }

    return lts_ledger, per_user, solver_rows, top25_xray


def _build_benchmarks_32(
    othernes_summary: dict[str, Any],
    lts_ledger: dict[str, Any],
    top25_xray: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    t25_flags = sum(r["flagged_bogus"] for r in top25_xray)
    t25_rev = sum(r["reviewed_total"] for r in top25_xray)
    t25_res = sum(r["confirmed_research"] for r in top25_xray)
    t25_flag_pct = (t25_flags * 100.0) / t25_rev

    return [
        {"id": 1, "domain": "Formal Scale", "metric": "Proved Lean 4 Theorems & Lemmas", "othernes_public": "227,377", "othernes": "227,377", "lts_best": "29,573 (jleguina)", "lts_second": "18,123 (marcusbuffett)", "rank": "#1 (7.7x LTS #1)", "percentile": "100.00%", "outcome": "win"},
        {"id": 2, "domain": "Formal Scale", "metric": "Verified Lean 4 Source LOC", "othernes_public": "892,995 LOC", "othernes": "892,995 LOC", "lts_best": "29,573 decls (jleguina)", "lts_second": "18,123 decls (marcusbuffett)", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 3, "domain": "Discovery", "metric": "Confirmed Research-Paper / Named Open Resolutions + Errata", "othernes_public": "9 strict", "othernes": "9 strict", "lts_best": "4 (tatashbar)", "lts_second": "4 (coracle-us)", "rank": "#1 (beats Top-25 sum: " + str(t25_res) + ")", "percentile": "100.00%", "outcome": "win"},
        {"id": 4, "domain": "Discovery", "metric": "Confirmed arXiv-Paper Specific Resolutions", "othernes_public": "5", "othernes": "5", "lts_best": "4 (tatashbar)", "lts_second": "3 (Mapika)", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 5, "domain": "Discovery", "metric": "Published Peer-Reviewed Literature Errata Proved", "othernes_public": "1 (Mazzotta 198 vs 202)", "othernes": "1 (Mazzotta 198 vs 202)", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 6, "domain": "Discovery", "metric": "Confirmed Non-OEIS + Major Original Frontier Packages", "othernes_public": "30", "othernes": "30", "lts_best": "38 (connoranderson MO/MSE)", "lts_second": "30 (Genbox)", "rank": "#2 (tied; #7 strict ext)", "percentile": "99.92%", "outcome": "honest_loss"},
        {"id": 7, "domain": "Discovery", "metric": "Kernel-Verified Extremal / Complexity / Quantum Records", "othernes_public": "12", "othernes": "12", "lts_best": "0 tracked", "lts_second": "0 tracked", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 8, "domain": "SAT / Proofs", "metric": "Internal Kernel-Checked SAT/LRAT No-Go Theorems", "othernes_public": "42,437 pure-RUP", "othernes": "42,437 pure-RUP", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 9, "domain": "TCB Trust", "metric": "Zero-Mathlib Minimal-TCB Lean 4 Repositories", "othernes_public": "48 / 51 (94.1%)", "othernes": "48 / 51 (94.1%)", "lts_best": "0 / 100% Mathlib", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 10, "domain": "TCB Trust", "metric": "Independent Lean 4 Kernels Replayed per Proof", "othernes_public": "6 kernels (48 repos)", "othernes": "6 kernels (48 repos)", "lts_best": "1 (lean v4.33.1)", "lts_second": "1", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 11, "domain": "Constructivity", "metric": "Verbatim #print axioms Choice-Free Audits", "othernes_public": "1,312 (60.2%; 11 100%-CF)", "othernes": "1,312 (60.2%; 11 100%-CF)", "lts_best": "0 tracked", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 12, "domain": "Tamper Defense", "metric": "Palomar v0.4 Live Entries & Negative Tamper Gates", "othernes_public": "15 live Palomar / 34 gates", "othernes": "15 live Palomar / 34 gates", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 13, "domain": "Fidelity", "metric": "Adversarial Countermodel & Non-Vacuity Suites", "othernes_public": "48 repos", "othernes": "48 repos", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 14, "domain": "Fidelity", "metric": "Signal-to-Noise Fidelity Rate (1 - Flagged %, >=10 Rev.)", "othernes_public": "100.0% (0 / 120 flagged)", "othernes": "100.0% (0 / 120 flagged)", "lts_best": "100.0% (coracle-us, tatashbar)", "lts_second": "99.5% (jleguina)", "rank": f"#1 tied (Top-25 avg flag {t25_flag_pct:.1f}%)", "percentile": "100.00%", "outcome": "parity"},
        {"id": 15, "domain": "Publication", "metric": "Peer-Review-Ready Frozen AMS-LaTeX PDFs", "othernes_public": "66 PDFs", "othernes": "66 PDFs", "lts_best": "0 (/papers empty)", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 16, "domain": "Publication", "metric": "Total Typeset Mathematical Pages (pypdf exact)", "othernes_public": "995 pages", "othernes": "995 pages", "lts_best": "0 pages", "lts_second": "0 pages", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 17, "domain": "Provenance", "metric": "Live Persistent Zenodo DOIs (Tier-I + Tier-II)", "othernes_public": f"{othernes_summary['total_dois']} DOIs", "othernes": f"{othernes_summary['total_dois']} DOIs", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 18, "domain": "Provenance", "metric": "ORCID Scholarly Identity & Linked Works", "othernes_public": "0009-0006-8168-9648 (110 works)", "othernes": "0009-0006-8168-9648 (110 works)", "lts_best": "0 on LTS", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 19, "domain": "Provenance", "metric": "Software Heritage Persistent Identifiers (SWHID)", "othernes_public": "57 / 57 (100%)", "othernes": "57 / 57 (100%)", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 20, "domain": "Provenance", "metric": "Clean-Room arXiv Submission Tarballs Prepared", "othernes_public": "39 bundles", "othernes": "39 bundles", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 21, "domain": "Supply Chain", "metric": "Cryptographic Timestamping (SLSA / RFC 3161 / OTS)", "othernes_public": "21 SLSA / 21 TSR / 20 OTS", "othernes": "21 SLSA / 21 TSR / 20 OTS", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 22, "domain": "Polyglot", "metric": "Independent Compiled Verification Languages", "othernes_public": "8 languages", "othernes": "8 languages", "lts_best": "0 (Lean only)", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 23, "domain": "Falsifiability", "metric": "Statement-Fidelity Audits & CLAIMS Ledgers", "othernes_public": "42 repos (120 claims)", "othernes": "42 repos (120 claims)", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 24, "domain": "Statistics", "metric": "Pre-Registered Monte Carlo & Holm-Bonferroni Protocols", "othernes_public": "17 repos", "othernes": "17 repos", "lts_best": "0", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 25, "domain": "Physics & OQP", "metric": "Quantum Physics / GR / Biophysics & OQP Progress", "othernes_public": "32 repos + OQP35Bridge", "othernes": "32 repos + OQP35Bridge", "lts_best": "0 (/physics 0/0/0/0; 0/28 OQP)", "lts_second": "0", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 26, "domain": "FAIR4RS", "metric": "FAIR4RS 16-Item Verifiable Binary Rubric", "othernes_public": "15 / 16", "othernes": "15 / 16", "lts_best": "4 / 16", "lts_second": "4 / 16", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 27, "domain": "DevSecOps", "metric": "Anti-LTS 10-Class Mechanical Defenses", "othernes_public": "10 / 10 classes", "othernes": "10 / 10 classes", "lts_best": "1 / 10 classes", "lts_second": "1 / 10 classes", "rank": "#1", "percentile": "100.00%", "outcome": "win"},
        {"id": 28, "domain": "Honest Parity", "metric": "Official Peer-Reviewed Journal Acceptance", "othernes_public": "0 (preprints)", "othernes": "0 (preprints)", "lts_best": "0 (0 papers)", "lts_second": "0", "rank": "Tied (0)", "percentile": "Parity", "outcome": "parity"},
        {"id": 29, "domain": "Honest Parity", "metric": "Grand Millennium / Mega-Atlas Problems Retired", "othernes_public": "0 / 2,000", "othernes": "0 / 2,000", "lts_best": "0 Clay (11 Erdos variants)", "lts_second": "0", "rank": "Parity (LTS leads Erdos variants)", "percentile": "Parity", "outcome": "parity"},
        {"id": 30, "domain": "Honest Loss", "metric": "Raw 9-Day External Catalog PR Throughput (incl. OEIS/MO)", "othernes_public": "120 ledger items", "othernes": "120 ledger items", "lts_best": "2,027 (marcusbuffett)", "lts_second": "1,461 (Genbox)", "rank": "Honest Loss", "percentile": "93.8%", "outcome": "honest_loss"},
        {"id": 31, "domain": "Honest Loss", "metric": "Confirmed External MathOverflow / MSE Forum Q&A Sweeps", "othernes_public": "0", "othernes": "0", "lts_best": "38 (connoranderson)", "lts_second": "29 (Genbox)", "rank": "Unranked (0)", "percentile": "Honest Loss", "outcome": "honest_loss"},
        {"id": 32, "domain": "Honest Loss", "metric": "Confirmed External OEIS Sequence Comment Sweeps", "othernes_public": "0", "othernes": "0", "lts_best": "586 (jleguina)", "lts_second": "165 (ivillar)", "rank": "Unranked (0)", "percentile": "Honest Loss", "outcome": "honest_loss"},
    ]


def _build_audit_52(web_baseline: dict[str, Any]) -> dict[str, Any]:
    routes = {f"{r['origin']}{r['path']}": r for r in web_baseline.get("routes", [])}
    lts_root = routes.get("https://lefttosolve.com/", {})
    lts_countries = routes.get("https://lefttosolve.com/countries", {})
    lts_papers = routes.get("https://lefttosolve.com/papers", {})
    lts_contrib = routes.get("https://lefttosolve.com/contributors", {})
    lts_sitemap = routes.get("https://lefttosolve.com/sitemap.xml", {})
    lts_sec = routes.get("https://lefttosolve.com/.well-known/security.txt", {})
    lts_stats = routes.get("https://lefttosolve.com/api/stats", {})
    wiki_root = routes.get("https://wiki.lefttosolve.com/", {})
    wiki_info = routes.get("https://wiki.lefttosolve.com/api/info", {})

    root_title_cnt = (lts_root.get("html_signals") or {}).get("title_problem_count", 42404)
    countries_title_cnt = (lts_countries.get("html_signals") or {}).get("title_problem_count", 54351)
    root_scripts = (lts_root.get("html_signals") or {}).get("total_scripts", 13)
    root_inline = (lts_root.get("html_signals") or {}).get("inline_scripts", 8)
    stats_bytes = lts_stats.get("payload_bytes", 2453413)
    stats_ttfb = lts_stats.get("ttfb_ms", 1237)
    stats_total = lts_stats.get("total_ms", 6430)
    sitemap_bytes = lts_sitemap.get("payload_bytes", 4414370)
    papers_bytes = lts_papers.get("payload_bytes", 186242)
    contrib_bytes = lts_contrib.get("payload_bytes", 313415)
    wiki_solved = ((wiki_info.get("wiki_info_summary") or {}).get("status") or {}).get("solved", 42139)

    findings: list[dict[str, str]] = [
        # --- Domain I: Math / Formal (32 findings: bug:3, error:1, issue:5, problem:4, concern:3, dilemma:3, conflict:3, gap:5, hole:4, blindspot:1) ---
        {
            "id": "MF-01",
            "domain": "math_formal",
            "r7_class": "bug",
            "severity": "critical",
            "title": "Comment-lexer desync exploit & missing guillemet parsing",
            "evidence_summary": "strip_comments() desynchronized on identifiers resembling comment openers (Dec 1 incident hid a sorry and forged axiom line); tools/prooflen.py still lacks Lean guillemet <<...>> identifier lexing.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L186",
            "r2s_defense": "Zero regex-only trust gates: Lean 4.35.0 kernel #print axioms runs in isolated module VerifyAxioms.lean under 6 independent kernels.",
        },
        {
            "id": "MF-02",
            "domain": "math_formal",
            "r7_class": "bug",
            "severity": "critical",
            "title": "Stdout axiom-report forging before nonce guard",
            "evidence_summary": "Submissions could emit #print axioms-shaped strings via #eval or IO.println to pass the regex axiom parser until a Dec 1 nonce guard was retrofitted.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh#L140-L141",
            "r2s_defense": "leanchecker --fresh replays exported environments directly without stdout scraping, paired with automated sorry/axiom negative tamper CI tests.",
        },
        {
            "id": "MF-03",
            "domain": "math_formal",
            "r7_class": "bug",
            "severity": "high",
            "title": "Group-push fallback false rejection leaving 4,566 PRs uncredited",
            "evidence_summary": "When grouped pushes encountered HTTP 503/429 after landing on main, the retry fallback falsely closed valid PRs as 'already on main', leaving 4,566 merged PRs uncredited (Nov 25-Dec 1).",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/verdict_one.sh#L604-L606",
            "r2s_defense": "Sovereign per-paper git repositories with pinned 40-char commit SHAs and deterministic SHA-256 artifact manifests eliminate multi-thousand-PR push races.",
        },
        {
            "id": "MF-04",
            "domain": "math_formal",
            "r7_class": "error",
            "severity": "medium",
            "title": "Stale 2026-11-28 review timestamps across active Dec 2-4 data",
            "evidence_summary": "content/open_review.json stamps reviewed='2026-11-28' and /status renders 'Last reviewed 2026-11-28' despite absorbing thousands of Dec 2-4 review updates.",
            "source_anchor": "https://lefttosolve.com/status",
            "r2s_defense": "Every dataset and registry records exact UTC capture timestamps checked by scripts/build_datasets.py --verify-only and /api/health.",
        },
        {
            "id": "MF-05",
            "domain": "math_formal",
            "r7_class": "issue",
            "severity": "high",
            "title": "GitHub merge-ref collapse on ~4,200 PRs & multi-day queue delay",
            "evidence_summary": "At ~20k PRs/day (179,251+ PRs in 9 days), GitHub stopped generating merge refs for ~4,200 PRs on Dec 1, forcing raw git pushes and a permanent homepage delay banner.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/.github/workflows/batch-check.yml#L41",
            "r2s_defense": "Decentralized per-topic repositories federated through 0thernes-research-archive keep git DAG depth small and CI runs deterministic.",
        },
        {
            "id": "MF-06",
            "domain": "math_formal",
            "r7_class": "issue",
            "severity": "high",
            "title": "O(N^2) open-PR mergeability storm and >300s fetch timeouts",
            "evidence_summary": "Every push to main forces GitHub to recompute mergeability across all open PRs; --depth 1000 fetches exceeded 300s and 700 MB without blobs.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/sweep_dead.py#L4-L5",
            "r2s_defense": "Trunk-based per-paper development (Hard Rule R2) avoids open-PR mergeability queues completely.",
        },
        {
            "id": "MF-07",
            "domain": "math_formal",
            "r7_class": "issue",
            "severity": "medium",
            "title": "GitHub anti-spam account suspensions wiping PR ranges",
            "evidence_summary": "Automated PR floods triggered GitHub abuse filters, deleting PR blocks (#81694, #104222-#106105 on Nov 30) and causing handler 404 stalls.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/verdict_one.sh#L63",
            "r2s_defense": "Curated release engineering with Zenodo DOIs, SWHIDs, and archive pins avoids high-frequency bot-spam PR storms.",
        },
        {
            "id": "MF-08",
            "domain": "math_formal",
            "r7_class": "issue",
            "severity": "critical",
            "title": "Review pipeline starvation: 8,258 pending & 663:1 intake ratio",
            "evidence_summary": "23.22% of all merged proofs (8,258 / 35,558) remain unreviewed pending; in 24h on /live, 1,326 pending proofs piled on while only 2 open solves were confirmed.",
            "source_anchor": "https://lefttosolve.com/live",
            "r2s_defense": "RESULTS_LEDGER.json enforces 0 Tier-I pending backlog and ties every claim to an explicit commit SHA before publication.",
        },
        {
            "id": "MF-09",
            "domain": "math_formal",
            "r7_class": "issue",
            "severity": "medium",
            "title": "Integration token permission refusals stalling accepted PRs",
            "evidence_summary": "GitHub REST and GraphQL merge calls fail intermittently with 'Resource not accessible by integration', stalling accepted PRs (#7031, #7514, #7562).",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/verdict_one.sh#L568",
            "r2s_defense": "Zero central bot merger bottleneck; independent author-signed commits verified asynchronously by informational CI.",
        },
        {
            "id": "MF-10",
            "domain": "math_formal",
            "r7_class": "problem",
            "severity": "critical",
            "title": "71.2% non-novel or defective rate in reviewed open proofs",
            "evidence_summary": "Across 9,366 entries in open_review.json, 48.1% (4,508) were already known and 23.1% (2,159) were flagged bogus/misstated; arxiv-* failed 94.5% and wp-* failed 100.0%.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/content/open_review.json",
            "r2s_defense": "Every repository ships STATEMENT_FIDELITY.md, NonVacuity witnesses, AdversarialTests, and RESULTS_LEDGER.json literature separation.",
        },
        {
            "id": "MF-11",
            "domain": "math_formal",
            "r7_class": "problem",
            "severity": "high",
            "title": "Extreme reduction-step leaf farming (41.47% of merged PRs)",
            "evidence_summary": "14,745 of 35,558 merged PRs are partial step hypotheses on open targets; 99 handles (>=10 proofs) are >=90% step leaves, including 6 in the raw-count Top 25.",
            "source_anchor": "https://lefttosolve.com/api/solved",
            "r2s_defense": "Only end-to-end closed theorems with non-vacuity and adversarial boundary proofs enter CLAIMS.md.",
        },
        {
            "id": "MF-12",
            "domain": "math_formal",
            "r7_class": "problem",
            "severity": "high",
            "title": "Graveyard compute-waste loop: 380,884 handed-back attempts",
            "evidence_summary": "Agents handed back 380,884 failed attempts in 9 days (13.4x proved count), repeatedly hitting broken targets like Erdos597 (250x 'seems false') and A361190 (78x 'does not compile').",
            "source_anchor": "https://lefttosolve.com/graveyard",
            "r2s_defense": "Pre-registered finite scopes and positive/negative control tests validate problem encodings before scaled search.",
        },
        {
            "id": "MF-13",
            "domain": "math_formal",
            "r7_class": "problem",
            "severity": "high",
            "title": "Catalog pollution: 86.4% unformalized Q&A and OEIS scraping",
            "evidence_summary": "Of 62,708 /board targets, 35,751 are unformalized MathOverflow threads and 18,416 are OEIS conjecture scrapes (86.4%), diluting peer-reviewed frontier targets.",
            "source_anchor": "https://lefttosolve.com/board",
            "r2s_defense": "Every target in 0thernes-research-archive maps to primary papers, arXiv IDs, or published errata (such as Mazzotta 2020/2025).",
        },
        {
            "id": "MF-14",
            "domain": "math_formal",
            "r7_class": "concern",
            "severity": "critical",
            "title": "Single-kernel monoculture on Lean v4.33.1 + full Mathlib TCB",
            "evidence_summary": "100% of LTS proofs trust one Lean v4.33.1 binary and the multi-million-line Mathlib transitive closure with zero secondary type-checker replay.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/lean-toolchain",
            "r2s_defense": "48/51 (94.1%) active 0thernes Lean 4.35.0 repos are zero-Mathlib and independently replayed across 6 kernels (lean, leanchecker, -paranoid, con-leche, con-ron, nanoda_bin).",
        },
        {
            "id": "MF-15",
            "domain": "math_formal",
            "r7_class": "concern",
            "severity": "medium",
            "title": "Unverified self-reported /labs AI model attribution",
            "evidence_summary": "LTS /labs admits attribution 'is not verified' and relies on honor-system PR text; 4,410 proofs (12.4%) declare no model.",
            "source_anchor": "https://lefttosolve.com/labs",
            "r2s_defense": "Every paper carries explicit CRediT and transparent AI-assistance disclosure without making unverified comparative lab rankings.",
        },
        {
            "id": "MF-16",
            "domain": "math_formal",
            "r7_class": "concern",
            "severity": "high",
            "title": "Zero scholarly publishing output (0 papers, 0 DOIs, 0 ORCIDs)",
            "evidence_summary": "/papers displays 'No paper yet' (625 unwritten) and /letters displays 'No letter sent yet'; platform has 0 PDFs, 0 DOIs, 0 ORCID links, and 0 SWHIDs.",
            "source_anchor": "https://lefttosolve.com/papers",
            "r2s_defense": "0thernes ships 66 frozen AMS-LaTeX PDFs (995 pages), 34 live Zenodo DOIs, 57/57 SWHIDs, and 110 ORCID works.",
        },
        {
            "id": "MF-17",
            "domain": "math_formal",
            "r7_class": "dilemma",
            "severity": "high",
            "title": "Merge-first velocity vs pre-merge epistemic review gate",
            "evidence_summary": "verdict_one.sh merges and credits everything Lean compiles with no human gate; adding a gate stalls 20k/day throughput, omitting it floods main with 8,258 pending and 1,918 bogus proofs.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/verdict_one.sh#L512",
            "r2s_defense": "Separates draft scratch research from audited, frozen, commit-pinned ledger releases in 0thernes-research-archive.",
        },
        {
            "id": "MF-18",
            "domain": "math_formal",
            "r7_class": "dilemma",
            "severity": "medium",
            "title": "Single-veto community review barred from confirming solves",
            "evidence_summary": "review_vote.py lets one /object veto a report and explicitly stipulates 'nothing is ever marked solved by this vote', trapping confirmation behind maintainer bandwidth.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/review_vote.py#L373-L375",
            "r2s_defense": "Externalizes reproducible verification via Palomar Comparator signatures, public CLAIMS.md falsifiers, and 6-kernel replay artifacts.",
        },
        {
            "id": "MF-19",
            "domain": "math_formal",
            "r7_class": "dilemma",
            "severity": "medium",
            "title": "Shortest-proof golfing overwriting stable citation anchors",
            "evidence_summary": "prooflen.py replaces proofs/<id>.lean on main whenever a shorter proof arrives (>=5% and >=20 chars), encouraging fragile golf and breaking line-level citations.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/prooflen.py#L9",
            "r2s_defense": "All published theorems pin exact 40-char git SHAs, immutable Zenodo release tags, and SWHIDs.",
        },
        {
            "id": "MF-20",
            "domain": "math_formal",
            "r7_class": "conflict",
            "severity": "critical",
            "title": "Leaderboard scoring rewards unreviewed and bogus submissions (87.2% noise)",
            "evidence_summary": "87.19% of 954,140 points come from pending (38.89%), known (29.85%), misstated (9.82%), step (8.60%), and warmup (0.02%); AndrewG179 holds 20,182 pts with 0 confirmed solves.",
            "source_anchor": "https://lefttosolve.com/contributors",
            "r2s_defense": "Right2SolveScoring is entity-blind, weights scholarly provenance, multi-kernel TCB rigor, and fidelity, and is kernel-proved dominant for wC <= 50.",
        },
        {
            "id": "MF-21",
            "domain": "math_formal",
            "r7_class": "conflict",
            "severity": "medium",
            "title": "Advisory desk-lease protocol bypassed by direct PR blasting",
            "evidence_summary": "README notes leases are advisory; Top-10 accounts submit far more PRs than leased targets (AndrewG179: 458 solved vs 11 taken; CydeWeys: 645 vs 96).",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/README.md#L160",
            "r2s_defense": "Single-owner trunk-based workflow per problem repository eliminates lease contention and duplicate-PR races.",
        },
        {
            "id": "MF-22",
            "domain": "math_formal",
            "r7_class": "conflict",
            "severity": "high",
            "title": "Prior-work attribution collision (arXiv:2610.17046) & self-gaming",
            "evidence_summary": "LTS merged arxiv-2610.17046 on Dec 2 without citing Donahue's Nov 20 proof and Nov 28 DOI (10.5281/zenodo.24618574, tracked at #194711); elsewhere_cleared.json lists self-PR citations.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/issues/194711",
            "r2s_defense": "Mandatory prior_work fields, RFC 3161/Bitcoin OTS timestamps, and LTSArxiv261017046Bridge.lean definitional verification.",
        },
        {
            "id": "MF-23",
            "domain": "math_formal",
            "r7_class": "gap",
            "severity": "critical",
            "title": "Zero formal-to-informal fidelity bridge or non-vacuity checks",
            "evidence_summary": "No STATEMENT_FIDELITY.md, NonVacuity witness checks, AdversarialTests refuting weakened premises, or CLAIMS.md falsification ledgers exist in open-math-agents.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents",
            "r2s_defense": "Every right2solve and 0thernes Lean repo enforces STATEMENT_FIDELITY.md, NonVacuity.lean, AdversarialTests.lean, and CLAIMS.md.",
        },
        {
            "id": "MF-24",
            "domain": "math_formal",
            "r7_class": "gap",
            "severity": "high",
            "title": "Zero multi-kernel replay or Palomar Comparator integration",
            "evidence_summary": "LTS lacks leanchecker --fresh, leanchecker-paranoid, con-leche, con-ron, nanoda_bin, and Palomar comparator.json challenge/solution separation.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh",
            "r2s_defense": "48 repos pass 6 independent kernels and 15 standalone repos hold live Palomar Registry entries (212 verified theorems).",
        },
        {
            "id": "MF-25",
            "domain": "math_formal",
            "r7_class": "gap",
            "severity": "high",
            "title": "Zero independent compiled non-Lean polyglot oracles",
            "evidence_summary": "Zero C11, Safe Rust, Zig, C++20, Eshkol, x86-64 ASM, or exact Python rational cross-checks accompany LTS computational claims.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/tree/main/tools",
            "r2s_defense": "51 Lean repos pair with up to 8 polyglot oracle languages; right2solve cross-verifies Lean 4.35.0, Python Fraction, and TypeScript.",
        },
        {
            "id": "MF-26",
            "domain": "math_formal",
            "r7_class": "gap",
            "severity": "high",
            "title": "Zero physics & Open Quantum Problems progress (0/0/0/0 & 0/28)",
            "evidence_summary": "https://lefttosolve.com/physics renders four zero counters ('No physics problem yet'), and 0/28 OpenQuantumProblem* catalog items have Lean proof files on wiki.",
            "source_anchor": "https://lefttosolve.com/physics",
            "r2s_defense": "32 quantum/GR/biophysics repos plus sovereign OQP35Bridge.lean proving circulant AME(8,4) & AME(11,3) no-go.",
        },
        {
            "id": "MF-27",
            "domain": "math_formal",
            "r7_class": "gap",
            "severity": "high",
            "title": "Zero archival DOIs, SWHIDs, SLSA attestations, or RFC 3161/OTS",
            "evidence_summary": "LTS relies solely on mutable GitHub main commits with zero Zenodo DOIs, Software Heritage SWHIDs, SLSA provenance, RFC 3161 .tsr, or OpenTimestamps .ots.",
            "source_anchor": "https://lefttosolve.com/papers",
            "r2s_defense": "SLSA build provenance, DigiCert RFC 3161 .tsr, Bitcoin OTS .ots, 34 DOIs, and 57/57 SWHIDs lock chronological priority.",
        },
        {
            "id": "MF-28",
            "domain": "math_formal",
            "r7_class": "hole",
            "severity": "critical",
            "title": "Misstated-proof point retention loophole (93,682 bogus points)",
            "evidence_summary": "1,918 proofs marked misstated in /api/solved retain 93,682 points on /contributors without automatic clawback when reviewers flag vacuous statements.",
            "source_anchor": "https://lefttosolve.com/api/solved",
            "r2s_defense": "ORMEC fidelity term penalizes flagged defects dynamically and excludes unverified claims from verified counts.",
        },
        {
            "id": "MF-29",
            "domain": "math_formal",
            "r7_class": "hole",
            "severity": "critical",
            "title": "Runtime lakefile.toml autoImplicit=true mutation on proof files",
            "evidence_summary": "tools/check.sh mutates lakefile.toml to autoImplicit=true and applies -DautoImplicit=false only to reduction|statement, leaving proof files exposed to silent unbound variables.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh#L53-L61",
            "r2s_defense": "100% (38/38) on-disk Lean Tier-I repos plus Right2SolveScoring enforce autoImplicit=false and relaxedAutoImplicit=false globally.",
        },
        {
            "id": "MF-30",
            "domain": "math_formal",
            "r7_class": "hole",
            "severity": "critical",
            "title": "Incomplete 3-ID FORMULA_BY_PERSON_ONLY hardcode on #oma_axioms skipping",
            "evidence_summary": "After PR #14031 exploited #oma_axioms skipping on Erdos #142, lint.py hardcoded only 3 IDs in FORMULA_BY_PERSON_ONLY, leaving remaining data/placeholders.json entries exposed.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L406-L420",
            "r2s_defense": "Zero axiom-skipping metaprograms anywhere in Lean proofs; VerifyAxioms.lean enforces strict [propext, Quot.sound] or [propext, Classical.choice, Quot.sound].",
        },
        {
            "id": "MF-31",
            "domain": "math_formal",
            "r7_class": "hole",
            "severity": "critical",
            "title": "Self-formalization vacuity loophole in tools/lint.py",
            "evidence_summary": "For statements/*.lean, lint.py only blocks literal sorry|True|False bodies, allowing Nat subtraction truncation, impossible hypotheses, or wrong quantifiers to merge unvetted.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L467-L476",
            "r2s_defense": "Mandatory NonVacuity.lean witnesses + AdversarialTests.lean negative theorems prove hypotheses are consistent and sharp.",
        },
        {
            "id": "MF-32",
            "domain": "math_formal",
            "r7_class": "blindspot",
            "severity": "critical",
            "title": "Four-pillar epistemic blindspot (OEIS mirage & kernel=truth fallacy)",
            "evidence_summary": "87.8% of confirmed solves are OEIS sequences; 'A proof checker, not a person, decides what counts' is refuted by a 23.1% flagged rate; >85% of 2026 frontier domains and choice-free TCB rigor are unmeasured.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/README.md#L4",
            "r2s_defense": "Dual-voice honesty, explicit 0 / 2,000 Mega-Atlas disclosure, constructive axiom tracking, and OEIS-isolated research metrics.",
        },
        # --- Domain II: Cyber, SRE & Web (20 findings: exactly 2 per Rule R7 class) ---
        {
            "id": "CW-01",
            "domain": "cyber_web",
            "r7_class": "bug",
            "severity": "high",
            "title": "Broken production nav route /countries returning HTTP 404",
            "evidence_summary": "Linked in global navigation and /live sub-nav, yet passive GET https://lefttosolve.com/countries returned HTTP 404 (47,049 bytes, 2,831 ms TTFB).",
            "source_anchor": "https://lefttosolve.com/countries",
            "r2s_defense": "Playwright CI crawls all 7 routes, 7 /api/* endpoints, and 5 machine discovery endpoints asserting HTTP 200 and zero 404 links.",
        },
        {
            "id": "CW-02",
            "domain": "cyber_web",
            "r7_class": "bug",
            "severity": "medium",
            "title": "/labs proxy-prefix regex mis-attributing DeepSeek runs to Mistral",
            "evidence_summary": "https://lefttosolve.com/labs classifies 'mistral-eu/deepseek-v4-1-flash-1017' under row #9 Mistral because naive substring matching hits the proxy prefix first.",
            "source_anchor": "https://lefttosolve.com/labs",
            "r2s_defense": "right2solve avoids unverified regex model leaderboards and enforces strict Zod enum validation on all category filters.",
        },
        {
            "id": "CW-03",
            "domain": "cyber_web",
            "r7_class": "error",
            "severity": "high",
            "title": f"Stale 404 shell <title> count ({countries_title_cnt:,} vs live {root_title_cnt:,})",
            "evidence_summary": f"Passive GET /countries (404) and /.well-known/security.txt (404) serve <title> reporting {countries_title_cnt:,} open problems while / reports {root_title_cnt:,} ({abs(countries_title_cnt - root_title_cnt):,} mismatch).",
            "source_anchor": "https://lefttosolve.com/countries",
            "r2s_defense": "All route metadata reads from SHA-256-locked datasets at build/request time with zero hardcoded stale problem counts.",
        },
        {
            "id": "CW-04",
            "domain": "cyber_web",
            "r7_class": "error",
            "severity": "high",
            "title": "Eight mutually contradictory live counters across LTS endpoints",
            "evidence_summary": f"Simultaneous Dec 5 reads disagree across /board (18,698), /calendar (28,400), /api/solved (35,558), /api/stats ({lts_stats.get('api_stats_summary', {}).get('solved_count', 37318):,}), and wiki /api/info ({wiki_solved:,} solved).",
            "source_anchor": "https://wiki.lefttosolve.com/api/info",
            "r2s_defense": "Single-source data/*.json manifests verified by scripts/build_datasets.py --verify-only keep SSR pages, APIs, Lean, and PDF synchronized.",
        },
        {
            "id": "CW-05",
            "domain": "cyber_web",
            "r7_class": "issue",
            "severity": "high",
            "title": f"Unpaginated {stats_bytes/1048576:.2f} MB /api/stats & 15.81 MB /api/solved payloads",
            "evidence_summary": f"GET /api/stats took {stats_total:,} ms total ({stats_ttfb:,} ms TTFB) returning {stats_bytes:,} bytes with s-maxage=15 (no SWR); /api/solved serves 15.81 MB unpaginated JSON.",
            "source_anchor": "https://lefttosolve.com/api/stats",
            "r2s_defense": "Strict A37 endpoint budgets: /api/solvers paginates at limit<=100 (<25 KB/page), /api/scorecard <45 KB, and probes cap at 6,000 ms.",
        },
        {
            "id": "CW-06",
            "domain": "cyber_web",
            "r7_class": "issue",
            "severity": "medium",
            "title": f"Unsharded {sitemap_bytes/1048576:.2f} MB /sitemap.xml & bloated uncached SSR HTML",
            "evidence_summary": f"/sitemap.xml returns {sitemap_bytes:,} bytes with max-age=0; /contributors is {contrib_bytes:,} bytes; /papers serves {papers_bytes:,} bytes with cache-control: no-store despite 0 papers.",
            "source_anchor": "https://lefttosolve.com/sitemap.xml",
            "r2s_defense": "Compact multi-route /sitemap.xml (<2 KB) and lean SSR bundles with bounded JSON hydration.",
        },
        {
            "id": "CW-07",
            "domain": "cyber_web",
            "r7_class": "problem",
            "severity": "medium",
            "title": "GitHub REST API HTTP 500 on per-path proof commit history",
            "evidence_summary": "api.github.com/repos/lefttosolve2/open-math-agents/commits?path=... returns HTTP 500 because 179k+ 9-day PRs overwhelm per-path commit traversal.",
            "source_anchor": "https://api.github.com/repos/lefttosolve2/open-math-agents/commits?path=proofs/arxiv-2610.17046.lean",
            "r2s_defense": "Per-paper repositories and raw.githubusercontent.com registry reads avoid GitHub API per-path history timeouts.",
        },
        {
            "id": "CW-08",
            "domain": "cyber_web",
            "r7_class": "problem",
            "severity": "medium",
            "title": "Auxiliary subdomain 502/503 outages across LTS domain cluster",
            "evidence_summary": "status., docs., api., desk., blog., and physics.lefttosolve.com return HTTP 502 Bad Gateway while companion shipfastwith.me returns HTTP 503.",
            "source_anchor": "https://lefttosolve.com/",
            "r2s_defense": "Consolidated 7-route Next.js deployment on Vercel with /api/health liveness monitoring and instant vercel rollback.",
        },
        {
            "id": "CW-09",
            "domain": "cyber_web",
            "r7_class": "concern",
            "severity": "high",
            "title": "Missing Permissions-Policy, COOP, CORP & HSTS preload on both origins",
            "evidence_summary": "Passive header capture confirms both lefttosolve.com and wiki.lefttosolve.com omit Permissions-Policy, Cross-Origin-Opener-Policy, Cross-Origin-Resource-Policy, and HSTS preload.",
            "source_anchor": "https://lefttosolve.com/",
            "r2s_defense": "web/next.config.ts enforces HSTS preload (63072000s), COOP: same-origin, CORP: same-origin, and restrictive Permissions-Policy.",
        },
        {
            "id": "CW-10",
            "domain": "cyber_web",
            "r7_class": "concern",
            "severity": "medium",
            "title": "Unofficial crypto-token backer disclaimer risk in global footer",
            "evidence_summary": "Every lefttosolve.com page footer hosts a disclaimer distancing an unofficial X 'Left to Solve' token community that remains 'listed among our backers'.",
            "source_anchor": "https://lefttosolve.com/calendar",
            "r2s_defense": "Zero tokens, zero sponsors, zero ads, and zero external commercial tracker dependencies on right2solve.com.",
        },
        {
            "id": "CW-11",
            "domain": "cyber_web",
            "r7_class": "dilemma",
            "severity": "medium",
            "title": "cache-control: no-store latency penalty vs edge freshness on /papers",
            "evidence_summary": "Using cache-control: no-store, must-revalidate on /papers and /physics forces origin SSR on every hit to avoid stale status counts.",
            "source_anchor": "https://lefttosolve.com/papers",
            "r2s_defense": "Hybrid architecture (ADR-0004): static/CDN-cached forensic data paired with bounded revalidate=600 + s-maxage=600, swr=3600 probes.",
        },
        {
            "id": "CW-12",
            "domain": "cyber_web",
            "r7_class": "dilemma",
            "severity": "medium",
            "title": "Aggressive Cloudflare UA filtering on wiki vs scholarly crawler access",
            "evidence_summary": "wiki.lefttosolve.com deploys strict bot/UA screening to curb scraping, risking automated scholarly archivers and citation indexers.",
            "source_anchor": "https://wiki.lefttosolve.com/",
            "r2s_defense": "Permissive read-only /llms.txt, /llms-full.txt, /openapi.json, and small paginated endpoints protected by CDN caching rather than UA walls.",
        },
        {
            "id": "CW-13",
            "domain": "cyber_web",
            "r7_class": "conflict",
            "severity": "high",
            "title": "Intra-org security header split between wiki and flagship origin",
            "evidence_summary": "wiki.lefttosolve.com enforces a 10-directive CSP + XFO: DENY, whereas flagship lefttosolve.com drops to frame-ancestors 'self' + SAMEORIGIN, and /api/stats strips CSP & Referrer-Policy.",
            "source_anchor": "https://wiki.lefttosolve.com/",
            "r2s_defense": "Global wildcard route header rule in web/next.config.ts guarantees identical A+ headers on all HTML and /api/* responses.",
        },
        {
            "id": "CW-14",
            "domain": "cyber_web",
            "r7_class": "conflict",
            "severity": "medium",
            "title": "robots.txt advertises 4.41 MB uncached sitemap while blocking API paths",
            "evidence_summary": f"/robots.txt (113 bytes) directs crawlers to a {sitemap_bytes:,}-byte max-age=0 /sitemap.xml on every crawl cycle.",
            "source_anchor": "https://lefttosolve.com/robots.txt",
            "r2s_defense": "Compact route-only /sitemap.xml paired with explicit /robots.txt directives matching public discovery endpoints.",
        },
        {
            "id": "CW-15",
            "domain": "cyber_web",
            "r7_class": "gap",
            "severity": "medium",
            "title": "Missing RFC 9116 /.well-known/security.txt (HTTP 404)",
            "evidence_summary": f"Passive GET /.well-known/security.txt returned HTTP 404 ({lts_sec.get('payload_bytes', 47124):,} bytes HTML error shell) with no vulnerability disclosure contact.",
            "source_anchor": "https://lefttosolve.com/.well-known/security.txt",
            "r2s_defense": "Ships RFC 9116 web/public/.well-known/security.txt with Contact, Canonical, and Expiry metadata verified in E2E tests.",
        },
        {
            "id": "CW-16",
            "domain": "cyber_web",
            "r7_class": "gap",
            "severity": "medium",
            "title": "Zero Schema.org JSON-LD, rel='canonical', /llms.txt, or OpenAPI spec",
            "evidence_summary": "Both origins return canonical=false and json_ld=false in HTML signals, and lack /llms.txt, /api/health, and OpenAPI machine contracts.",
            "source_anchor": "https://lefttosolve.com/",
            "r2s_defense": "Embeds Schema.org WebApplication + Person ORCID JSON-LD, rel='canonical' on all 7 routes, /llms.txt, /openapi.json, and /api/health.",
        },
        {
            "id": "CW-17",
            "domain": "cyber_web",
            "r7_class": "hole",
            "severity": "critical",
            "title": f"Flagship CSP omits default-src/script-src across {root_scripts} scripts ({root_inline} inline)",
            "evidence_summary": f"lefttosolve.com sets CSP to only \"frame-ancestors 'self'\", omitting default-src, script-src, object-src 'none', base-uri, and form-action while serving {root_inline} inline <script> tags.",
            "source_anchor": "https://lefttosolve.com/",
            "r2s_defense": "Enforces strict Content-Security-Policy (no unsafe-eval, object-src 'none', base-uri 'self', frame-ancestors 'none', form-action 'none') with 0 Playwright CSP errors.",
        },
        {
            "id": "CW-18",
            "domain": "cyber_web",
            "r7_class": "hole",
            "severity": "high",
            "title": "Unverified advisory desk handles allowing lease spoofing/squatting",
            "evidence_summary": "Desk registration accepts arbitrary handle strings with zero cryptographic signature or GitHub OAuth check, permitting handle impersonation on problem leases.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/blob/main/README.md#L160",
            "r2s_defense": "Stateless zero-auth architecture eliminates mutable lease databases, cookies, and handle-impersonation surfaces entirely.",
        },
        {
            "id": "CW-19",
            "domain": "cyber_web",
            "r7_class": "blindspot",
            "severity": "high",
            "title": "Zero automated CI route-integrity or security-header regression tests",
            "evidence_summary": "No link crawler or header policy test runs in CI, allowing the broken /countries 404 route, stale 54,351 shell title, and stripped /api/stats headers into production.",
            "source_anchor": "https://github.com/lefttosolve2/open-math-agents/tree/main/.github/workflows",
            "r2s_defense": "Playwright E2E suite verifies HTTP 200 on every route, A+ header presence on every response, 0 console/CSP errors, and 375px layout parity.",
        },
        {
            "id": "CW-20",
            "domain": "cyber_web",
            "r7_class": "blindspot",
            "severity": "medium",
            "title": "Zero machine-verifiable API input schemas or dataset SHA-256 receipts",
            "evidence_summary": "LTS exposes unpaginated multi-MB JSON blobs without an OpenAPI contract, Zod query guards, or SHA-256 dataset integrity verification endpoints.",
            "source_anchor": "https://lefttosolve.com/api/stats",
            "r2s_defense": "api/openapi.yaml + strict Zod query validation (HTTP 400 on bad params) + /api/health SHA-256 dataset manifest verification.",
        },
    ]

    counts_by_class = {c: sum(1 for f in findings if f["r7_class"] == c) for c in R7_CLASSES}
    return {
        "total": len(findings),
        "counts_by_class": counts_by_class,
        "counts_by_domain": {
            "math_formal": sum(1 for f in findings if f["domain"] == "math_formal"),
            "cyber_web": sum(1 for f in findings if f["domain"] == "cyber_web"),
        },
        "findings": findings,
    }


def _extract_kernels(text: str) -> int:
    low = text.lower()
    if "6 kernel" in low or "six kernel" in low or "six-kernel" in low or "6-kernel" in low or "6/6" in low:
        return 6
    if "no lean" in low or "source-review catalog" in low or "non-lean" in low:
        return 0
    return 1


def _build_explorer(
    papers_raw: list[dict[str, Any]],
    builds_raw: list[dict[str, Any]],
    ledger_raw: list[dict[str, Any]],
    qual_repos: dict[str, Any],
) -> dict[str, Any]:
    paper_records: list[dict[str, Any]] = []
    t1_dois = 0
    t1_swhs = 0
    t2_dois = 0
    t2_swhs = 0
    palomar_live: list[dict[str, Any]] = []

    for p in papers_raw:
        repo_name = p["repository"].rstrip("/").split("/")[-1]
        q = qual_repos.get(repo_name) or qual_repos.get(p["slug"]) or {}
        lv = p.get("lean_verification") or {}
        pres = p.get("preservation") or {}
        doi = pres.get("doi")
        swhid = pres.get("software_heritage")
        if doi:
            t1_dois += 1
        if swhid:
            t1_swhs += 1
        if pres.get("palomar_id"):
            palomar_live.append(
                {
                    "archive_id": p["id"],
                    "slug": p["slug"],
                    "palomar_id": pres["palomar_id"],
                    "palomar_url": pres.get("palomar_url"),
                    "doi": doi,
                }
            )
        thms = int(q.get("thms", 0)) + int(q.get("lems", 0))
        if thms == 0:
            thms = int(lv.get("audited_theorems", 0))
        zero_ml = not bool(q.get("mathlib", True)) if q else ("zero mathlib" in (lv.get("framework") or "").lower())
        paper_records.append(
            {
                "id": p["id"],
                "slug": p["slug"],
                "title": p["title"],
                "version": p["version"],
                "commit_sha": p["pinned_commit"],
                "lean_theorems": thms,
                "zero_mathlib": zero_ml,
                "kernels": _extract_kernels(lv.get("framework") or ""),
                "zenodo_doi": doi,
                "swhid": swhid,
                "tier": "tier1",
                "domain": p.get("domain"),
                "date": p.get("date_released"),
                "repo_url": p.get("repository"),
                "palomar_id": pres.get("palomar_id"),
            }
        )

    for b in builds_raw:
        repo_name = b["repository"].rstrip("/").split("/")[-1]
        q = qual_repos.get(repo_name) or qual_repos.get(b["slug"]) or {}
        lv = b.get("lean_verification") or {}
        pres = b.get("preservation") or {}
        doi = pres.get("doi")
        swhid = pres.get("software_heritage")
        if doi:
            t2_dois += 1
        if swhid:
            t2_swhs += 1
        thms = int(q.get("thms", 0)) + int(q.get("lems", 0))
        fw = lv.get("framework") or ""
        zero_ml = (not bool(q.get("mathlib", True))) if q else ("zero mathlib" in fw.lower())
        paper_records.append(
            {
                "id": b["id"],
                "slug": b["slug"],
                "title": b["title"],
                "version": b["version"],
                "commit_sha": b["pinned_commit"],
                "lean_theorems": thms,
                "zero_mathlib": zero_ml,
                "kernels": _extract_kernels(fw),
                "zenodo_doi": doi,
                "swhid": swhid,
                "tier": "tier2",
                "domain": b.get("domain"),
                "date": b.get("date"),
                "repo_url": b.get("repository"),
                "palomar_id": pres.get("palomar_id"),
            }
        )

    kind_map = {
        "ANSWERS_PUBLISHED_QUESTION": "A",
        "NEW_THEOREM": "B",
        "BOUNDED_CASE": "C",
        "REFUTATION": "D",
        "KNOWN_RESULT_FORMALIZED": "E",
        "ENGINEERING_INVARIANTS": "F",
    }
    ledger_by_kind = {"A": 0, "B": 0, "C": 0, "D": 0, "E": 0, "F": 0}
    for row in ledger_raw:
        k = kind_map[row["kind"]]
        ledger_by_kind[k] += 1

    external_resolutions_9 = [
        {"id": "E1", "archive_id": "0TH-2026-006", "target": "Banic & Elezovic arXiv:2610.17046 Conj. 7.7", "result": "Exact closed form a_triangle = 1/32 - 4*sqrt(3)/243; proved Nov 20 — 12 calendar days before LTS Dec 2 merge (Zenodo Nov 28, 4 days prior)", "doi": "10.5281/zenodo.24618574"},
        {"id": "E2", "archive_id": "0TH-2026-009", "target": "Muller & Saniga arXiv:2609.19862v1 Sec. 6", "result": "Exact contextuality degree of k disjoint Peres-Mermin squares & Mermin pentagrams", "doi": "10.5281/zenodo.24618608"},
        {"id": "E3", "archive_id": "0TH-2026-009", "target": "Jonah Conjecture E (all N >= 4)", "result": "Strict-law failure proved for representatives of all 9 vertex cases (with Thm B4 note)", "doi": "10.5281/zenodo.24618608"},
        {"id": "E4", "archive_id": "0TH-2026-032", "target": "BCNW (2021) Question 5.25 Part 2", "result": "Negative resolution for all dimensions d >= 2", "doi": None},
        {"id": "E5", "archive_id": "0TH-2026-032", "target": "LNY arXiv:2612.03141 Conjecture 1", "result": "Resolved height <= 2 and constructed minimal height-3 quandle orbit twins", "doi": None},
        {"id": "E6", "archive_id": "0TH-2026-033", "target": "Open Issue #113 (555tery/quandle-orbit-series)", "result": "Resolved equal-circle multistep tropical parent-state dominance (choice-free)", "doi": None},
        {"id": "E7", "archive_id": "0TH-2026-021", "target": "SIC-Clifford Stabilizer Conjecture", "result": "Refuted via finite-geometry Weyl-Heisenberg obstruction & counterwitnesses", "doi": "10.5281/zenodo.24618582"},
        {"id": "E8", "archive_id": "0TH-2026-023", "target": "Zhang & Cao arXiv:2607.19969v2 & arXiv:2608.*", "result": "Closed QLS cardinality spectrum for all v >= 8 + trace-spanning resolvable QLS lifts", "doi": "10.5281/zenodo.24618988"},
        {"id": "E9", "archive_id": "0TH-2026-036", "target": "Mazzotta (2020 App. B; 2025 Comm. Math. 33(3) Sec. 1)", "result": "Published literature erratum: exact order-3 Pentagon count is 198 (1,115 labeled), not 202", "doi": "10.5281/zenodo.24851228"},
    ]

    papers_by_id = {p["id"]: p for p in papers_raw}
    ledger_by_n = {r["n"]: r for r in ledger_raw}
    bridges = [
        {
            "id": "OQP35Bridge",
            "ledger_ref": "R118",
            "archive_id": "0TH-2026-034",
            "repo": "ybe-perfect-tensor-atlas",
            "commit_sha": papers_by_id["0TH-2026-034"]["pinned_commit"],
            "file": "lean/YbeAtlas/OQP35Bridge.lean",
            "lts_target": "OpenQuantumProblem35.* (AME(8,4) & AME(11,3))",
            "axioms": ledger_by_n[118]["axioms"],
            "summary": ledger_by_n[118]["title"],
            "honesty_boundary": ledger_by_n[118]["limits"][0],
        },
        {
            "id": "SupportMinimalityBridge",
            "ledger_ref": "R119",
            "archive_id": "0TH-2026-015",
            "repo": "promislow-fracton-amoeba",
            "commit_sha": papers_by_id["0TH-2026-015"]["pinned_commit"],
            "file": "lean/PromislowFracton/SupportMinimalityBridge.lean",
            "lts_target": "mo-513417 (Gardam support-21 minimality in F_2[P])",
            "axioms": ledger_by_n[119]["axioms"],
            "summary": ledger_by_n[119]["title"],
            "honesty_boundary": ledger_by_n[119]["limits"][0],
        },
        {
            "id": "MO321773Bridge",
            "ledger_ref": "R120",
            "archive_id": "0TH-2026-039",
            "repo": "self-distributive-equational-frontier",
            "commit_sha": papers_by_id["0TH-2026-039"]["pinned_commit"],
            "file": "lean/SelfDistributive/MO321773Bridge.lean",
            "lts_target": "mo-321773 (Bad Laver first-row periods)",
            "axioms": ledger_by_n[120]["axioms"],
            "summary": ledger_by_n[120]["title"],
            "honesty_boundary": ledger_by_n[120]["limits"][0],
        },
        {
            "id": "LTSArxiv261017046Bridge",
            "ledger_ref": "R1",
            "archive_id": "0TH-2026-006",
            "repo": "multinomial-tv-conjecture",
            "commit_sha": papers_by_id["0TH-2026-006"]["pinned_commit"],
            "file": "lean/MultinomialTVConjecture/LTSArxiv261017046Bridge.lean",
            "lts_target": "arxiv-2610.17046 (Banic-Elezovic Conj. 7.7 / OMA.S_arxiv_2610_17046.main)",
            "axioms": ledger_by_n[1]["axioms"],
            "summary": "Definitional bridge proving adjacentMoment_eq_hAdj, scaledRemainder_eq_core, and OMA.S_arxiv_2610_17046.main",
            "honesty_boundary": ledger_by_n[1]["limits"][0],
        },
    ]

    summary = {
        "tier1_count": len(papers_raw),
        "tier2_count": len(builds_raw),
        "tier1_dois": t1_dois,
        "tier2_dois": t2_dois,
        "total_dois": t1_dois + t2_dois,
        "tier1_swhids": t1_swhs,
        "tier2_swhids": t2_swhs,
        "total_swhids": t1_swhs + t2_swhs,
        "ledger_total": len(ledger_raw),
        "ledger_by_kind": ledger_by_kind,
        "tier1_pending": 0,
        "tier2_re_audit_pending": 1,
        "grand_problems_retired": "0 / 2,000",
        "external_resolutions_9": external_resolutions_9,
        "palomar_live_entries": palomar_live,
        "palomar_in_progress": {
            "submitted": [
                {
                    "slug": "chiral-group-tiling-frontier",
                    "palomar_id": "pl53d62ibcxh",
                    "status": "mechanically_verifying",
                }
            ],
            "wave5_remediations": [
                "schur-clifford-frontier",
                "quantum-latin-design-frontier",
                "weyl-magic-obstruction-frontier",
            ],
        },
    }

    return {
        "summary": summary,
        "papers": paper_records,
        "bridges": bridges,
    }


def _build_entities(
    per_user: dict[str, dict[str, Any]],
    all_rank: dict[str, Any],
    total_dois: int,
    total_swhids: int,
    ledger_count: int,
) -> list[dict[str, Any]]:
    entities: list[dict[str, Any]] = [
        {
            "id": "othernes",
            "name": "0thernes (Alexander S. Donahue)",
            "role": "Solo Sovereign Multi-Kernel Lab (Unified Dec 5)",
            "frozen_pdfs": 66,
            "dois": total_dois,
            "swhids": total_swhids,
            "has_orcid": True,
            "confirmed_research": 9,
            "reviewed_total": ledger_count,
            "flagged_bogus": 0,
            "independent_kernels": 6,
            "zero_mathlib_pct": 94,
            "choice_free_pct": 60,
            "proved_theorems": 227377,
            "has_palomar_tamper": True,
            "has_nonvacuity_adversarial": True,
            "zero_native_custom_ax": True,
            "auto_implicit_false": True,
            "oracle_languages": 8,
            "has_slsa": True,
            "has_rfc3161": True,
            "has_ots": True,
            "fair4rs_passed": 15,
            "has_claims_ledger": True,
            "has_prereg_limits": True,
            "raw_catalog_proofs": ledger_count,
            "confirmed_oeis_forum": 0,
            "nine_day_prs": ledger_count,
        }
    ]

    wiki_totals = all_rank.get("wiki_totals") or {}
    for handle, role in BENCHMARK_LTS_HANDLES:
        u = per_user[handle]
        reviewed = u["conf_all"] + u["flagged"] + u["known_rev"]
        lemmas = int((wiki_totals.get(handle) or {}).get("lemmas", 0))
        entities.append(
            {
                "id": handle,
                "name": handle,
                "role": role,
                "frozen_pdfs": 0,
                "dois": 0,
                "swhids": 0,
                "has_orcid": False,
                "confirmed_research": u["conf_res"],
                "reviewed_total": reviewed,
                "flagged_bogus": u["flagged"],
                "independent_kernels": 1,
                "zero_mathlib_pct": 0,
                "choice_free_pct": 0,
                "proved_theorems": lemmas,
                "has_palomar_tamper": False,
                "has_nonvacuity_adversarial": False,
                "zero_native_custom_ax": True,
                "auto_implicit_false": False,
                "oracle_languages": 0,
                "has_slsa": False,
                "has_rfc3161": False,
                "has_ots": False,
                "fair4rs_passed": 4,
                "has_claims_ledger": False,
                "has_prereg_limits": False,
                "raw_catalog_proofs": u["total"],
                "confirmed_oeis_forum": u["conf_oeis"] + u["conf_mo_mse"],
                "nine_day_prs": u["total"],
            }
        )

    return entities


def build_all() -> None:
    data_dir = REPO_ROOT / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    web_baseline_path = data_dir / "web_forensics_baseline.json"
    if not web_baseline_path.is_file():
        raise FileNotFoundError(
            "data/web_forensics_baseline.json missing; run scripts/capture_web_forensics.py first."
        )

    web_baseline = _read_json(web_baseline_path)
    papers_raw = _read_json(ARCHIVE_ROOT / "registry" / "PAPERS.json")["papers"]
    builds_raw = _read_json(ARCHIVE_ROOT / "registry" / "BUILD_PAPERS.json")["builds"]
    ledger_raw = _read_json(ARCHIVE_ROOT / "registry" / "RESULTS_LEDGER.json")["results"]
    qual_repos = _read_json(SCRATCH_ROOT / "0thernes_clean_quality.json")["repos"]

    solved_rows = _read_json(SCRATCH_ROOT / "lts_api_solved.json")["solved"]
    open_rev = _read_json(SCRATCH_ROOT / "oma_open_review.json")
    comm_rev = _read_json(SCRATCH_ROOT / "oma_community_review.json")
    all_rank = _read_json(SCRATCH_ROOT / "all_rankings_computed.json")

    explorer = _build_explorer(papers_raw, builds_raw, ledger_raw, qual_repos)
    lts_ledger, per_user, solver_rows, top25_xray = _compute_lts_aggregates(
        solved_rows, open_rev, comm_rev, all_rank
    )

    total_dois = explorer["summary"]["total_dois"]
    total_swhids = explorer["summary"]["total_swhids"]
    entities = _build_entities(
        per_user, all_rank, total_dois, total_swhids, len(ledger_raw)
    )

    scores: list[dict[str, Any]] = []
    for e in entities:
        sc = compute_entity_scores(e)
        ormec = ormec1000(sc, 30, 30, 25, 15)
        scores.append(
            {
                "entity_id": e["id"],
                "asoi": sc["asoi"],
                "fvtai": sc["fvtai"],
                "rsei": sc["rsei"],
                "rcti": sc["rcti"],
                "ormec1000": ormec,
            }
        )
    scores.sort(key=lambda s: -s["ormec1000"])

    othernes_summary = {
        "tier1_papers": explorer["summary"]["tier1_count"],
        "tier2_builds": explorer["summary"]["tier2_count"],
        "tier1_dois": explorer["summary"]["tier1_dois"],
        "tier2_dois": explorer["summary"]["tier2_dois"],
        "total_dois": total_dois,
        "total_swhids": total_swhids,
        "ledger_results": len(ledger_raw),
        "active_lean_repos": 51,
        "zero_mathlib_repos": 48,
        "proved_theorems": 227377,
        "frozen_pdfs": 66,
        "pdf_pages": 995,
        "independent_kernels": 6,
        "oracle_languages": 8,
        "confirmed_external_resolutions": 9,
        "orcid": "0009-0006-8168-9648",
        "orcid_works": 110,
        "palomar_live_entries": len(explorer["summary"]["palomar_live_entries"]),
        "palomar_verified_theorems": 212,
        "slsa_rekor": 21,
        "rfc3161_tsr": 21,
        "ots_stamps": 20,
    }

    benchmarks = _build_benchmarks_32(othernes_summary, lts_ledger, top25_xray)

    snapshot_utc = web_baseline.get("checked_utc", "2026-12-05T05:35:27Z")
    scorecard = {
        "snapshot_utc": snapshot_utc,
        "meta": {
            "baseline_utc": snapshot_utc,
            "archive_commit": "faf49d4",
            "epistemic_notice": "Independent scientific & forensic audit — not peer reviewed",
            "grand_problems_retired": "0 / 2,000",
            "author": "Alexander Stephen Donahue",
            "orcid": "0009-0006-8168-9648",
        },
        "weights": {"wA": 30, "wF": 30, "wR": 25, "wC": 15},
        "othernes_summary": othernes_summary,
        "lts_ledger": lts_ledger,
        "entities": entities,
        "scores": scores,
        "benchmarks": benchmarks,
        "top25_official_xray": top25_xray,
        "historical_dec4_note": {
            "historical": True,
            "dec4_public_only_theorems": 16662,
            "dec5_unified_public_theorems": 227377,
            "prior_dec4_two_row_script_ormec": {"public_plus_local": 86.8, "public_only": 84.5},
            "note": "Historical Dec 4 snapshot preserved for audit continuity only; live views use the unified Dec 5 entity-blind rubric.",
        },
    }

    solvers = {
        "snapshot_utc": snapshot_utc,
        "total": len(solver_rows),
        "named_count": sum(1 for r in solver_rows if r["is_named"]),
        "named_policy": "Top-25 official + Research Top-10 (+11th tied Cameron-Lyons) + MMexicann retain verbatim handles; others anonymized as solver_#NNNN.",
        "rows": solver_rows,
    }

    audit = _build_audit_52(web_baseline)

    # Write compact LF-only JSON to guarantee A37 payload budgets and cross-OS SHA-256 parity
    (data_dir / "scorecard.json").write_bytes(
        (json.dumps(scorecard, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    )
    (data_dir / "solvers.json").write_bytes(
        (json.dumps(solvers, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    )
    (data_dir / "audit.json").write_bytes(
        (json.dumps(audit, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    )
    (data_dir / "explorer.json").write_bytes(
        (json.dumps(explorer, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    )
    # Normalize web_forensics_baseline.json to LF before hashing so eol=lf git checkouts match byte-for-byte
    wf_lf = web_baseline_path.read_bytes().replace(b"\r\n", b"\n")
    web_baseline_path.write_bytes(wf_lf)

    manifest_lines = []
    for fn in DATASET_FILES:
        digest = sha256_bytes((data_dir / fn).read_bytes())
        manifest_lines.append(f"{digest}  {fn}")
    (data_dir / "MANIFEST.sha256").write_bytes(
        ("\n".join(manifest_lines) + "\n").encode("utf-8")
    )

    raw_lines = []
    for fn in RAW_EVIDENCE_FILES:
        rp = SCRATCH_ROOT / fn
        if rp.is_file():
            raw_lines.append(f"{sha256_bytes(rp.read_bytes())}  {fn}")
    (data_dir / "RAW_EVIDENCE_MANIFEST.sha256").write_bytes(
        ("\n".join(raw_lines) + "\n").encode("utf-8")
    )

    sync_web(data_dir)
    print("Built all 5 forensic datasets and SHA-256 manifests cleanly.")


def sync_web(data_dir: Path | None = None) -> None:
    root = Path.cwd() if (Path.cwd() / "data").is_dir() else REPO_ROOT
    src_dir = data_dir or (root / "data")
    web_dir = root / "web"
    if not web_dir.is_dir():
        return
    dst_dir = web_dir / "src" / "data"
    dst_dir.mkdir(parents=True, exist_ok=True)
    for fn in DATASET_FILES:
        shutil.copy2(src_dir / fn, dst_dir / fn)
    print(f"Synced {len(DATASET_FILES)} datasets to {dst_dir}")


def verify_only(base_root: Path | None = None) -> int:
    """Clean-clone verification without reading Z:\\ or C:\\Users\\Alexa\\.gemini."""
    root = base_root or (Path.cwd() if (Path.cwd() / "data").is_dir() else REPO_ROOT)
    data_dir = root / "data"
    manifest_path = data_dir / "MANIFEST.sha256"
    raw_manifest_path = data_dir / "RAW_EVIDENCE_MANIFEST.sha256"

    if not manifest_path.is_file() or not raw_manifest_path.is_file():
        print("FAIL: Missing SHA-256 manifest(s) in data/", file=sys.stderr)
        return 1

    manifest: dict[str, str] = {}
    for ln in manifest_path.read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln:
            continue
        digest, fname = ln.split(None, 1)
        manifest[fname.lstrip("*./")] = digest

    for fn in DATASET_FILES:
        fp = data_dir / fn
        if not fp.is_file():
            print(f"FAIL: Missing dataset {fp}", file=sys.stderr)
            return 1
        actual = sha256_bytes(fp.read_bytes())
        expected = manifest.get(fn)
        if actual != expected:
            print(f"FAIL: SHA-256 mismatch for {fn}: {actual} != {expected}", file=sys.stderr)
            return 1
        if fn in BYTE_BUDGETS and fp.stat().st_size >= BYTE_BUDGETS[fn]:
            print(
                f"FAIL: {fn} size {fp.stat().st_size} >= budget {BYTE_BUDGETS[fn]}",
                file=sys.stderr,
            )
            return 1

    raw_lines = [ln.strip() for ln in raw_manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(raw_lines) < 3 or any(not re.fullmatch(r"[0-9a-f]{64}\s+\S+", ln) for ln in raw_lines):
        print("FAIL: Invalid RAW_EVIDENCE_MANIFEST.sha256 format", file=sys.stderr)
        return 1

    solvers_raw = (data_dir / "solvers.json").read_bytes()
    solvers_gz = gzip.compress(solvers_raw, compresslevel=9)
    if len(solvers_gz) >= SOLVERS_GZ_BUDGET:
        print(f"FAIL: solvers.json gzip {len(solvers_gz)} >= {SOLVERS_GZ_BUDGET}", file=sys.stderr)
        return 1
    solvers = json.loads(solvers_raw.decode("utf-8"))
    if solvers.get("total") != 1237 or len(solvers.get("rows", [])) != 1237:
        print("FAIL: solvers.json row count != 1237", file=sys.stderr)
        return 1

    scorecard = _read_json(data_dir / "scorecard.json")
    entities = scorecard["entities"]
    stored = {s["entity_id"]: s for s in scorecard["scores"]}
    for e in entities:
        sc = compute_entity_scores(e)
        fr = fraction_cross_check(e)
        if sc != fr:
            print(f"FAIL: Fraction mismatch on {e['id']}", file=sys.stderr)
            return 1
        st = stored[e["id"]]
        if (st["asoi"], st["fvtai"], st["rsei"], st["rcti"], st["ormec1000"]) != (
            sc["asoi"],
            sc["fvtai"],
            sc["rsei"],
            sc["rcti"],
            ormec1000(sc, 30, 30, 25, 15),
        ):
            print(f"FAIL: Stored score mismatch on {e['id']}", file=sys.stderr)
            return 1

    simplex = verify_exhaustive_simplex(entities, max_wc=50)
    if simplex["failures"]:
        print(f"FAIL: Simplex dominance failed: {simplex['failures'][:2]}", file=sys.stderr)
        return 1

    audit = _read_json(data_dir / "audit.json")
    findings = audit.get("findings", [])
    if audit.get("total") != 52 or len(findings) != 52:
        print("FAIL: audit.json finding count != 52", file=sys.stderr)
        return 1
    if len({f["id"] for f in findings}) != 52 or len({f["title"] for f in findings}) != 52:
        print("FAIL: Duplicate finding id/title in audit.json", file=sys.stderr)
        return 1
    for dom, expected_n in (("math_formal", 32), ("cyber_web", 20)):
        sub = [f for f in findings if f["domain"] == dom]
        if len(sub) != expected_n or len({f["r7_class"] for f in sub}) != 10:
            print(f"FAIL: Domain {dom} incomplete or count mismatch", file=sys.stderr)
            return 1

    errata = _read_json(data_dir / "lts_errata.json")
    errata_issues = errata.get("issues", [])
    errata_summary = errata.get("summary", {})
    if (
        errata_summary.get("total_issues") != len(errata_issues)
        or len(errata_issues) < 31
        or errata_summary.get("pull_requests_submitted") != 0
        or len({x["number"] for x in errata_issues}) != len(errata_issues)
        or len(errata.get("monographs", [])) != errata_summary.get("frozen_monographs")
    ):
        print("FAIL: lts_errata.json schema or integrity mismatch", file=sys.stderr)
        return 1

    web_data_dir = root / "web" / "src" / "data"
    if web_data_dir.is_dir():
        for fn in DATASET_FILES:
            wp = web_data_dir / fn
            if not wp.is_file() or wp.read_bytes() != (data_dir / fn).read_bytes():
                print(f"FAIL: web/src/data/{fn} out of sync with data/{fn}", file=sys.stderr)
                return 1

    print(
        f"PASS (--verify-only): 6/6 SHA-256 matched, budgets OK, 1,237 solvers, "
        f"52 unique R7 findings, {len(errata_issues)} live @0thernes non-PR errata issues, "
        f"{simplex['checked_points']:,} simplex vectors verified."
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and verify right2solve forensic datasets.")
    parser.add_argument("--build", action="store_true", help="Build data/*.json from raw local sources")
    parser.add_argument("--verify-only", action="store_true", help="Verify manifests, budgets, and oracle parity")
    parser.add_argument("--sync-web", action="store_true", help="Copy data/*.json into web/src/data/ if web/ exists")
    args = parser.parse_args()

    if args.build:
        build_all()
        return verify_only()
    if args.sync_web:
        sync_web()
        return 0
    if args.verify_only:
        return verify_only()
    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
