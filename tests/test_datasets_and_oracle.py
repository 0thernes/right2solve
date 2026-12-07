# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

"""Falsifiable tests for Task 2 datasets, passive forensics schema, and exact scoring oracle."""

from __future__ import annotations

import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
SCRIPTS_DIR = REPO_ROOT / "scripts"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

EXPECTED_ENTITY_IDS = {
    "othernes",
    "marcusbuffett",
    "jleguina",
    "Genbox",
    "ivillar",
    "xor2k",
    "Volkopat",
    "dogaozden",
    "Mapika",
    "coracle-us",
    "tatashbar",
    "connoranderson",
    "Solfanbtc",
    "max-otc",
    "AndrewG179",
}

ENTITY_KEYS = {
    "id",
    "name",
    "role",
    "frozen_pdfs",
    "dois",
    "swhids",
    "has_orcid",
    "confirmed_research",
    "reviewed_total",
    "flagged_bogus",
    "independent_kernels",
    "zero_mathlib_pct",
    "choice_free_pct",
    "proved_theorems",
    "has_palomar_tamper",
    "has_nonvacuity_adversarial",
    "zero_native_custom_ax",
    "auto_implicit_false",
    "oracle_languages",
    "has_slsa",
    "has_rfc3161",
    "has_ots",
    "fair4rs_passed",
    "has_claims_ledger",
    "has_prereg_limits",
    "raw_catalog_proofs",
    "confirmed_oeis_forum",
    "nine_day_prs",
}

SCORE_KEYS = {"entity_id", "asoi", "fvtai", "rsei", "rcti", "ormec1000"}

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

EXPECTED_MATH_CLASS_COUNTS = {
    "bug": 3,
    "error": 1,
    "issue": 5,
    "problem": 4,
    "concern": 3,
    "dilemma": 3,
    "conflict": 3,
    "gap": 5,
    "hole": 4,
    "blindspot": 1,
}

NAMED_RESEARCH_AND_NON_OEIS_EXTRA = {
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


def _fraction_oracle(e: dict[str, object]) -> tuple[int, int, int, int]:
    """Independent reference arithmetic using exact rational floor comparisons."""
    frozen_pdfs = int(e["frozen_pdfs"])  # type: ignore[arg-type]
    dois = int(e["dois"])  # type: ignore[arg-type]
    swhids = int(e["swhids"])  # type: ignore[arg-type]
    has_orcid = bool(e["has_orcid"])
    confirmed_research = int(e["confirmed_research"])  # type: ignore[arg-type]
    reviewed_total = int(e["reviewed_total"])  # type: ignore[arg-type]
    flagged_bogus = int(e["flagged_bogus"])  # type: ignore[arg-type]

    fidelity = (
        0
        if reviewed_total == 0
        else int(Fraction((reviewed_total - flagged_bogus) * 200, reviewed_total))
    )
    asoi = (
        min(250, frozen_pdfs * 25)
        + min(100, dois * 10)
        + min(100, swhids * 10)
        + (50 if has_orcid else 0)
        + min(300, confirmed_research * 35)
        + fidelity
    )

    proved = int(e["proved_theorems"]) + 1  # type: ignore[arg-type]
    log2_p1 = 0 if proved <= 1 else proved.bit_length() - 1
    fvtai = (
        min(250, int(e["independent_kernels"]) * 42)  # type: ignore[arg-type]
        + int(Fraction(int(e["zero_mathlib_pct"]) * 150, 100))  # type: ignore[arg-type]
        + int(Fraction(int(e["choice_free_pct"]) * 100, 100))  # type: ignore[arg-type]
        + min(200, int(Fraction(log2_p1 * 200, 18)))
        + (100 if e["has_palomar_tamper"] else 0)
        + (100 if e["has_nonvacuity_adversarial"] else 0)
        + (50 if e["zero_native_custom_ax"] else 0)
        + (50 if e["auto_implicit_false"] else 0)
    )

    rsei = (
        min(250, int(e["oracle_languages"]) * 32)  # type: ignore[arg-type]
        + (100 if e["has_slsa"] else 0)
        + (75 if e["has_rfc3161"] else 0)
        + (75 if e["has_ots"] else 0)
        + int(Fraction(int(e["fair4rs_passed"]) * 250, 16))  # type: ignore[arg-type]
        + (125 if e["has_claims_ledger"] else 0)
        + (125 if e["has_prereg_limits"] else 0)
    )

    rcti = (
        min(400, int(Fraction(int(e["raw_catalog_proofs"]) * 400, 2027)))  # type: ignore[arg-type]
        + min(350, int(Fraction(int(e["confirmed_oeis_forum"]) * 350, 586)))  # type: ignore[arg-type]
        + min(250, int(Fraction(int(e["nine_day_prs"]) * 250, 2027)))  # type: ignore[arg-type]
    )
    return asoi, fvtai, rsei, rcti


def test_entity_blind_bounds_and_dominance() -> None:
    from scripts.verify_scoring_oracle import (
        compute_entity_scores,
        fraction_cross_check,
        nat_log2,
        ormec1000,
        verify_exhaustive_simplex,
    )

    assert nat_log2(0) == 0
    assert nat_log2(1) == 0
    assert nat_log2(2) == 1
    assert nat_log2(227377 + 1) == 17
    assert nat_log2(262144) == 18

    scorecard = json.loads((DATA_DIR / "scorecard.json").read_text(encoding="utf-8"))
    assert scorecard["meta"]["grand_problems_retired"] == "0 / 2,000"
    assert "not peer reviewed" in scorecard["meta"]["epistemic_notice"].lower()
    assert scorecard["weights"] == {"wA": 30, "wF": 30, "wR": 25, "wC": 15}

    entities = scorecard["entities"]
    scores = scorecard["scores"]
    assert len(entities) == 15
    assert len(scores) == 15
    assert {e["id"] for e in entities} == EXPECTED_ENTITY_IDS

    scores_by_id = {s["entity_id"]: s for s in scores}
    for e in entities:
        assert set(e.keys()) == ENTITY_KEYS
        assert e["reviewed_total"] >= e["flagged_bogus"]
        computed = compute_entity_scores(e)
        frac_expected = _fraction_oracle(e)
        assert (computed["asoi"], computed["fvtai"], computed["rsei"], computed["rcti"]) == frac_expected
        for k in ("asoi", "fvtai", "rsei", "rcti"):
            assert 0 <= computed[k] <= 1000
        std_ormec = ormec1000(computed, 30, 30, 25, 15)
        assert 0 <= std_ormec <= 100000
        assert set(scores_by_id[e["id"]].keys()) == SCORE_KEYS
        assert scores_by_id[e["id"]]["ormec1000"] == std_ormec
        assert scores_by_id[e["id"]]["asoi"] == computed["asoi"]
        assert scores_by_id[e["id"]]["fvtai"] == computed["fvtai"]
        assert scores_by_id[e["id"]]["rsei"] == computed["rsei"]
        assert scores_by_id[e["id"]]["rcti"] == computed["rcti"]

    oth_score = scores_by_id["othernes"]
    for eid, sc in scores_by_id.items():
        if eid != "othernes":
            assert oth_score["ormec1000"] > sc["ormec1000"] * 3

    # Exhaustive check across ALL integer simplex points (wA, wF, wR, wC) with wC <= 50
    simplex_result = verify_exhaustive_simplex(entities, max_wc=50)
    assert simplex_result["checked_points"] > 20000
    assert simplex_result["failures"] == []

    # Honest loss boundary at pure throughput weight wC = 100
    jleguina = scores_by_id["jleguina"]
    assert ormec1000(jleguina, 0, 0, 0, 100) > ormec1000(oth_score, 0, 0, 0, 100)

    # Negative checks: invalid entity metrics and weights must raise ValueError
    bad_entity = dict(entities[0], reviewed_total=5, flagged_bogus=6)
    with pytest.raises(ValueError, match="reviewed_total"):
        compute_entity_scores(bad_entity)
    for field, bad_val in (
        ("frozen_pdfs", -1),
        ("proved_theorems", -5),
        ("flagged_bogus", -1),
        ("zero_mathlib_pct", 101),
        ("choice_free_pct", 101),
        ("fair4rs_passed", 17),
    ):
        with pytest.raises(ValueError):
            compute_entity_scores(dict(entities[0], **{field: bad_val}))
        with pytest.raises(ValueError):
            fraction_cross_check(dict(entities[0], **{field: bad_val}))
    for bad_w in ((-1, 31, 35, 35), (30, 30, 25, 10)):
        with pytest.raises(ValueError):
            ormec1000(oth_score, *bad_w)
    for bad_sc in (
        dict(oth_score, asoi=1001),
        dict(oth_score, rcti=-1),
    ):
        with pytest.raises(ValueError):
            ormec1000(bad_sc, 30, 30, 25, 15)

    # Zero estimates & strict R6 outcome truthfulness in 32-benchmark matrix (25W / 3P / 4L)
    assert len(scorecard["benchmarks"]) == 32
    wins = [b for b in scorecard["benchmarks"] if b["outcome"] == "win"]
    parities = [b for b in scorecard["benchmarks"] if b["outcome"] == "parity"]
    honest_losses = [b for b in scorecard["benchmarks"] if b["outcome"] == "honest_loss"]
    assert len(wins) == 25
    assert len(parities) == 3
    assert len(honest_losses) == 4
    by_bench_id = {b["id"]: b for b in scorecard["benchmarks"]}
    assert by_bench_id[6]["outcome"] == "honest_loss"
    assert by_bench_id[14]["outcome"] == "parity"
    for b in scorecard["benchmarks"]:
        assert "~" not in str(b["othernes"])
        assert "~" not in str(b["lts_best"])


def test_lts_ledger_conservation() -> None:
    scorecard = json.loads((DATA_DIR / "scorecard.json").read_text(encoding="utf-8"))
    lts = scorecard["lts_ledger"]

    assert lts["total_proofs"] == 35558
    assert lts["total_points"] == 954140
    assert lts["unique_solvers"] == 1237
    assert lts["contributors_joined"] == 5705
    assert lts["handed_back_total"] == 380884

    outcomes = lts["outcomes"]
    expected_counts = {
        "pending": 8258,
        "known": 7862,
        "open": 2693,
        "misstated": 1918,
        "step": 14745,
        "warmup": 82,
    }
    expected_points = {
        "pending": 371102,
        "known": 284812,
        "open": 122251,
        "misstated": 93682,
        "step": 82100,
        "warmup": 193,
    }
    assert sum(outcomes[k]["count"] for k in expected_counts) == 35558
    assert sum(outcomes[k]["points"] for k in expected_points) == 954140
    for k in expected_counts:
        assert outcomes[k]["count"] == expected_counts[k]
        assert outcomes[k]["points"] == expected_points[k]

    non_confirmed_share = (954140 - outcomes["open"]["points"]) / 954140
    assert non_confirmed_share > 0.871

    vel_sum = sum(row["count"] for row in lts["daily_velocity"])
    assert vel_sum == 35558

    pfx_rows = {r["prefix"]: r for r in lts["open_review_by_prefix"]}
    assert sum(r["total"] for r in pfx_rows.values()) == 9366
    assert sum(r["confirmed"] for r in pfx_rows.values()) == 2699
    assert sum(r["known"] for r in pfx_rows.values()) == 4508
    assert sum(r["flagged"] for r in pfx_rows.values()) == 2159
    arxiv_row = pfx_rows["arxiv-*"]
    assert (arxiv_row["known"] + arxiv_row["flagged"]) / arxiv_row["total"] > 0.944
    wp_row = pfx_rows["wp-*"]
    assert wp_row["confirmed"] == 0


def test_audit_52_unique_single_class() -> None:
    audit = json.loads((DATA_DIR / "audit.json").read_text(encoding="utf-8"))
    findings = audit["findings"]
    assert audit["total"] == 52
    assert len(findings) == 52

    ids = [f["id"] for f in findings]
    titles = [f["title"] for f in findings]
    assert len(set(ids)) == 52
    assert len(set(titles)) == 52

    math_findings = [f for f in findings if f["domain"] == "math_formal"]
    cyber_findings = [f for f in findings if f["domain"] == "cyber_web"]
    assert len(math_findings) == 32
    assert len(cyber_findings) == 20

    required_keys = {
        "id",
        "domain",
        "r7_class",
        "severity",
        "title",
        "evidence_summary",
        "source_anchor",
        "r2s_defense",
    }
    for f in findings:
        assert set(f.keys()) == required_keys
        assert isinstance(f["r7_class"], str)
        assert f["r7_class"] in R7_CLASSES
        assert f["severity"] in {"critical", "high", "medium"}
        assert f["evidence_summary"].strip()
        assert f["source_anchor"].strip()
        assert f["r2s_defense"].strip()

    math_counts = {c: sum(1 for f in math_findings if f["r7_class"] == c) for c in R7_CLASSES}
    cyber_counts = {c: sum(1 for f in cyber_findings if f["r7_class"] == c) for c in R7_CLASSES}
    assert math_counts == EXPECTED_MATH_CLASS_COUNTS
    assert cyber_counts == {c: 2 for c in R7_CLASSES}
    assert audit["counts_by_class"] == {
        c: math_counts[c] + cyber_counts[c] for c in R7_CLASSES
    }


def test_payload_budgets_and_manifest() -> None:
    budgets = {
        "scorecard.json": 45 * 1024,
        "audit.json": 55 * 1024,
        "explorer.json": 65 * 1024,
        "lts_errata.json": 25 * 1024,
        "web_forensics_baseline.json": 18 * 1024,
    }
    for fn, limit in budgets.items():
        p = DATA_DIR / fn
        assert p.is_file(), f"Missing {p}"
        assert p.stat().st_size < limit, f"{fn} exceeded budget {limit}: {p.stat().st_size}"

    solvers_path = DATA_DIR / "solvers.json"
    assert solvers_path.is_file()
    solvers_bytes = solvers_path.read_bytes()
    solvers_gz = gzip.compress(solvers_bytes, compresslevel=9)
    assert len(solvers_gz) < 35 * 1024, f"solvers.json gzip {len(solvers_gz)} >= 35 KB"

    solvers_data = json.loads(solvers_bytes.decode("utf-8"))
    rows = solvers_data["rows"]
    assert solvers_data["total"] == 1237
    assert len(rows) == 1237

    expected_solver_keys = {
        "rank",
        "handle",
        "is_named",
        "official_points",
        "total_prs",
        "confirmed_open",
        "confirmed_research",
        "flagged_bogus",
        "flagged_rate_bps",
        "pending_prs",
    }
    for idx, row in enumerate(rows, start=1):
        assert set(row.keys()) == expected_solver_keys
        assert row["rank"] == idx
        assert 0 <= row["flagged_rate_bps"] <= 10000
        if idx <= 25 or row["handle"] in NAMED_RESEARCH_AND_NON_OEIS_EXTRA:
            assert row["is_named"] is True
            assert not row["handle"].startswith("solver_#")
        else:
            assert row["is_named"] is False
            assert row["handle"] == f"solver_#{idx:04d}"

    # Verify explorer.json structure and counts
    explorer = json.loads((DATA_DIR / "explorer.json").read_text(encoding="utf-8"))
    assert explorer["summary"]["tier1_count"] == 40
    assert explorer["summary"]["tier2_count"] == 17
    assert explorer["summary"]["total_dois"] == 34
    assert explorer["summary"]["total_swhids"] == 57
    assert explorer["summary"]["ledger_total"] == 120
    assert explorer["summary"]["tier1_pending"] == 0
    assert len(explorer["papers"]) == 57
    assert len(explorer["bridges"]) == 4
    assert len(explorer["summary"]["external_resolutions_9"]) == 9
    palomar_ids = {p["palomar_id"] for p in explorer["summary"]["palomar_live_entries"]}
    assert "PALOMAR-2026-12-03-000057" in palomar_ids
    assert len(palomar_ids) == 15
    assert "pl53d62ibcxh" in json.dumps(explorer["summary"]["palomar_in_progress"])

    # Verify web_forensics_baseline.json
    wf = json.loads((DATA_DIR / "web_forensics_baseline.json").read_text(encoding="utf-8"))
    assert len(wf["origins"]) >= 2
    for snap in wf["origins"]:
        for req_k in (
            "target_origin",
            "checked_utc",
            "freshness",
            "http_status",
            "ttfb_ms",
            "headers",
            "seo_flags",
            "countries_status",
        ):
            assert req_k in snap

    # Verify MANIFEST.sha256 byte-for-byte
    manifest_lines = [
        ln.strip()
        for ln in (DATA_DIR / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    parsed_manifest = {}
    for ln in manifest_lines:
        digest, fname = ln.split(None, 1)
        assert re.fullmatch(r"[0-9a-f]{64}", digest)
        parsed_manifest[fname.lstrip("*./")] = digest
    for fn in (
        "scorecard.json",
        "solvers.json",
        "audit.json",
        "explorer.json",
        "lts_errata.json",
        "web_forensics_baseline.json",
    ):
        actual = hashlib.sha256((DATA_DIR / fn).read_bytes()).hexdigest()
        assert parsed_manifest[fn] == actual

    raw_manifest = (DATA_DIR / "RAW_EVIDENCE_MANIFEST.sha256").read_text(encoding="utf-8")
    assert len([ln for ln in raw_manifest.splitlines() if ln.strip()]) >= 3

    # Legal & secret hygiene
    for p in list(DATA_DIR.glob("*.json")) + list(SCRIPTS_DIR.glob("*.py")) + [Path(__file__)]:
        txt = p.read_text(encoding="utf-8")
        assert not re.search(r"0thernes\s+LLC", txt), f"Forbidden LLC string in {p}"
        assert not re.search(
            r"submit\.palomar-registry\.org/s#[0-9a-f]{16,}", txt
        ), f"Private Palomar status fragment in {p}"


def test_verify_only_clean_clone_mode(tmp_path: Path) -> None:
    # Ensure all data files and manifests are LF-only and tracked by git (catches .gitignore/CRLF drift)
    for fn in (
        "audit.json",
        "explorer.json",
        "lts_errata.json",
        "scorecard.json",
        "solvers.json",
        "web_forensics_baseline.json",
        "MANIFEST.sha256",
        "RAW_EVIDENCE_MANIFEST.sha256",
    ):
        raw_bytes = (DATA_DIR / fn).read_bytes()
        assert b"\r\n" not in raw_bytes, f"CRLF detected in data/{fn}; breaks eol=lf MANIFEST parity"
        tracked = subprocess.run(
            ["git", "ls-files", "--error-unmatch", f"data/{fn}"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert tracked.returncode == 0, f"data/{fn} is NOT tracked by git!"

    clean_scripts = tmp_path / "scripts"
    clean_data = tmp_path / "data"
    shutil.copytree(SCRIPTS_DIR, clean_scripts)
    shutil.copytree(DATA_DIR, clean_data)

    env = dict(os.environ)
    env["RIGHT2SOLVE_CLEAN_CLONE_TEST"] = "1"
    res = subprocess.run(
        [sys.executable, str(clean_scripts / "build_datasets.py"), "--verify-only"],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"--verify-only failed: {res.stdout}\n{res.stderr}"

    # Negative tamper test: alter a single character and confirm --verify-only fails
    sc_path = clean_data / "scorecard.json"
    sc_bytes = sc_path.read_bytes()
    sc_path.write_bytes(sc_bytes + b"\n")
    tamper_res = subprocess.run(
        [sys.executable, str(clean_scripts / "build_datasets.py"), "--verify-only"],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
    )
    assert tamper_res.returncode != 0


LEAN_TO_JSON_FIELD = {
    "id": "id",
    "name": "name",
    "role": "role",
    "frozenPdfs": "frozen_pdfs",
    "dois": "dois",
    "swhids": "swhids",
    "hasOrcid": "has_orcid",
    "confirmedResearch": "confirmed_research",
    "reviewedTotal": "reviewed_total",
    "flaggedBogus": "flagged_bogus",
    "independentKernels": "independent_kernels",
    "zeroMathlibPct": "zero_mathlib_pct",
    "choiceFreePct": "choice_free_pct",
    "provedTheorems": "proved_theorems",
    "hasPalomarTamper": "has_palomar_tamper",
    "hasNonvacuityAdversarial": "has_nonvacuity_adversarial",
    "zeroNativeCustomAx": "zero_native_custom_ax",
    "autoImplicitFalse": "auto_implicit_false",
    "oracleLanguages": "oracle_languages",
    "hasSlsa": "has_slsa",
    "hasRfc3161": "has_rfc3161",
    "hasOts": "has_ots",
    "fair4rsPassed": "fair4rs_passed",
    "hasClaimsLedger": "has_claims_ledger",
    "hasPreregLimits": "has_prereg_limits",
    "rawCatalogProofs": "raw_catalog_proofs",
    "confirmedOeisForum": "confirmed_oeis_forum",
    "nineDayPrs": "nine_day_prs",
}

LEAN_ID_TO_DEF = {
    "othernes": "othernesMetrics",
    "marcusbuffett": "marcusbuffettMetrics",
    "jleguina": "jleguinaMetrics",
    "Genbox": "genboxMetrics",
    "ivillar": "ivillarMetrics",
    "xor2k": "xor2kMetrics",
    "Volkopat": "volkopatMetrics",
    "dogaozden": "dogaozdenMetrics",
    "Mapika": "mapikaMetrics",
    "coracle-us": "coracleUsMetrics",
    "tatashbar": "tatashbarMetrics",
    "connoranderson": "connorandersonMetrics",
    "Solfanbtc": "solfanbtcMetrics",
    "max-otc": "maxOtcMetrics",
    "AndrewG179": "andrewG179Metrics",
}


def _parse_lean_value(raw: str) -> object:
    raw = raw.strip()
    if raw == "true":
        return True
    if raw == "false":
        return False
    if raw.startswith('"') and raw.endswith('"'):
        return json.loads(raw)
    return int(raw)


def test_lean_definitions_and_scores_parity_with_json() -> None:
    lean_dir = REPO_ROOT / "lean"
    defs_path = lean_dir / "Right2SolveScoring" / "Definitions.lean"
    dom_path = lean_dir / "Right2SolveScoring" / "Dominance.lean"
    assert defs_path.is_file() and dom_path.is_file()

    scorecard = json.loads((DATA_DIR / "scorecard.json").read_text(encoding="utf-8"))
    defs_txt = defs_path.read_text(encoding="utf-8")
    dom_txt = dom_path.read_text(encoding="utf-8")

    # 1. Every entity raw field in Definitions.lean must match data/scorecard.json verbatim
    block_pat = re.compile(
        r"def\s+([A-Za-z0-9_]+)\s*:\s*EntityMetrics\s+where\s*\n((?:\s+[A-Za-z0-9_]+\s*:=\s*.*\n)+)",
        re.M,
    )
    parsed_entities: dict[str, dict[str, object]] = {}
    for m in block_pat.finditer(defs_txt):
        def_name = m.group(1)
        body = m.group(2)
        fields: dict[str, object] = {}
        for ln in body.splitlines():
            ln = ln.strip()
            if not ln:
                continue
            k, v = [p.strip() for p in ln.split(":=", 1)]
            fields[LEAN_TO_JSON_FIELD[k]] = _parse_lean_value(v)
        parsed_entities[def_name] = fields

    assert len(parsed_entities) == 15
    for ent in scorecard["entities"]:
        def_name = LEAN_ID_TO_DEF[ent["id"]]
        assert def_name in parsed_entities, f"Missing {def_name} in Definitions.lean"
        assert parsed_entities[def_name] == ent, f"Field drift on {ent['id']}"

    # 2. Every LTS ledger constant in Definitions.lean must match scorecard.json["lts_ledger"]
    nat_defs = {
        m.group(1): int(m.group(2))
        for m in re.finditer(r"^def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*(\d+)\s*$", defs_txt, re.M)
    }
    lts = scorecard["lts_ledger"]
    out = lts["outcomes"]
    pfx = {r["prefix"]: r for r in lts["open_review_by_prefix"]}
    comm = lts["community_review"]
    pol = lts["polarity"]
    expected_ledger_nats = {
        "ltsTotalProofs": lts["total_proofs"],
        "ltsTotalPoints": lts["total_points"],
        "ltsUniqueSolvers": lts["unique_solvers"],
        "ltsContributorsJoined": lts["contributors_joined"],
        "ltsHandedBackTotal": lts["handed_back_total"],
        "ltsCountPending": out["pending"]["count"],
        "ltsCountKnown": out["known"]["count"],
        "ltsCountOpen": out["open"]["count"],
        "ltsCountMisstated": out["misstated"]["count"],
        "ltsCountStep": out["step"]["count"],
        "ltsCountWarmup": out["warmup"]["count"],
        "ltsPtsPending": out["pending"]["points"],
        "ltsPtsKnown": out["known"]["points"],
        "ltsPtsOpen": out["open"]["points"],
        "ltsPtsMisstated": out["misstated"]["points"],
        "ltsPtsStep": out["step"]["points"],
        "ltsPtsWarmup": out["warmup"]["points"],
        "ltsOpenReviewConfirmed": sum(r["confirmed"] for r in lts["open_review_by_prefix"]),
        "ltsOpenReviewKnown": sum(r["known"] for r in lts["open_review_by_prefix"]),
        "ltsOpenReviewFlagged": sum(r["flagged"] for r in lts["open_review_by_prefix"]),
        "ltsOpenReviewTotal": sum(r["total"] for r in lts["open_review_by_prefix"]),
        "ltsArxivTotal": pfx["arxiv-*"]["total"],
        "ltsArxivConfirmed": pfx["arxiv-*"]["confirmed"],
        "ltsArxivKnown": pfx["arxiv-*"]["known"],
        "ltsArxivFlagged": pfx["arxiv-*"]["flagged"],
        "ltsWpTotal": pfx["wp-*"]["total"],
        "ltsWpConfirmed": pfx["wp-*"]["confirmed"],
        "ltsWpKnown": pfx["wp-*"]["known"],
        "ltsWpFlagged": pfx["wp-*"]["flagged"],
        "ltsCommFlagged": comm["flagged"],
        "ltsCommKnown": comm["known"],
        "ltsCommChecked": comm["checked"],
        "ltsCommTotal": comm["total"],
        "ltsPolarityAllDisproof": pol["all"]["disproof"],
        "ltsPolarityAllProof": pol["all"]["proof"],
        "ltsPolarityNonOeisProof": pol["confirmed_non_oeis"]["proof"],
        "ltsPolarityNonOeisDisproof": pol["confirmed_non_oeis"]["disproof"],
    }
    for k, expected_v in expected_ledger_nats.items():
        assert nat_defs[k] == expected_v, f"Ledger constant drift on {k}: {nat_defs.get(k)} != {expected_v}"

    vel_m = re.search(r"def\s+ltsDailyVelocityCounts\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", defs_txt)
    assert vel_m is not None
    lean_vel = [int(x.strip()) for x in vel_m.group(1).split(",")]
    assert lean_vel == [r["count"] for r in lts["daily_velocity"]]

    # 3. Every expected score equality in Dominance.lean must match scorecard.json["scores"]
    scores_by_id = {s["entity_id"]: s for s in scorecard["scores"]}
    def_to_id = {v: k for k, v in LEAN_ID_TO_DEF.items()}
    assert re.search(
        r"asoi\s+othernesMetrics\s*=\s*1000\s*∧\s*fvtai\s+othernesMetrics\s*=\s*939\s*∧\s*"
        r"rsei\s+othernesMetrics\s*=\s*984\s*∧\s*rcti\s+othernesMetrics\s*=\s*37\s*∧\s*"
        r"ormec1000\s+othernesMetrics\s+stdWA\s+stdWF\s+stdWR\s+stdWC\s*=\s*83325",
        dom_txt,
    )
    oth_sc = scores_by_id["othernes"]
    assert (oth_sc["asoi"], oth_sc["fvtai"], oth_sc["rsei"], oth_sc["rcti"], oth_sc["ormec1000"]) == (
        1000,
        939,
        984,
        37,
        83325,
    )

    lts_score_pat = re.compile(
        r"\(asoi\s+([A-Za-z0-9_]+)\s*=\s*(\d+)\s*∧\s*fvtai\s+\1\s*=\s*(\d+)\s*∧\s*rsei\s+\1\s*=\s*(\d+)\s*∧\s*"
        r"rcti\s+\1\s*=\s*(\d+)\s*∧\s*ormec1000\s+\1\s+30\s+30\s+25\s+15\s*=\s*(\d+)\)"
    )
    seen_lts_defs: set[str] = set()
    for m in lts_score_pat.finditer(dom_txt):
        dname = m.group(1)
        seen_lts_defs.add(dname)
        eid = def_to_id[dname]
        st = scores_by_id[eid]
        assert (int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))) == (
            st["asoi"],
            st["fvtai"],
            st["rsei"],
            st["rcti"],
            st["ormec1000"],
        ), f"Score drift in Dominance.lean for {eid}"
    assert len(seen_lts_defs) == 14


def test_lean_trust_base_and_axioms_verbatim() -> None:
    lean_dir = REPO_ROOT / "lean"
    lakefile = (lean_dir / "lakefile.toml").read_text(encoding="utf-8")
    assert (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.35.0"
    assert "autoImplicit = false" in lakefile
    assert "relaxedAutoImplicit = false" in lakefile
    assert "require " not in lakefile.lower()
    dt_m = re.search(r"defaultTargets\s*=\s*\[([^\]]+)\]", lakefile)
    assert dt_m is not None
    assert "Challenge" not in dt_m.group(1)

    chal_path = lean_dir / "Challenge.lean"
    chal_txt = chal_path.read_text(encoding="utf-8")
    assert len(chal_txt.splitlines()) <= 1000
    assert chal_path.stat().st_size <= 100 * 1024
    assert "public import Right2SolveScoring.Definitions" in chal_txt
    assert "Right2SolveScoring.Dominance" not in chal_txt

    comp = json.loads((lean_dir / "comparator.json").read_text(encoding="utf-8"))
    assert comp["challenge_module"] == "Challenge"
    assert comp["solution_module"] == "Solution"
    assert comp["permitted_axioms"] == ["propext", "Quot.sound"]
    assert len(comp["theorem_names"]) == 6

    for lf in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in lf.parts:
            continue
        raw = lf.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {lf}"
        txt = raw.decode("utf-8")
        assert not re.search(r"0thernes\s+LLC", txt), f"Forbidden LLC string in {lf}"
        assert txt.splitlines()[0].strip() == "module", f"{lf} missing `module` on line 1"
        if lf.name in ("Challenge.lean", "VerifyAxioms.lean"):
            continue
        code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        for pat in (
            r"\bsorry\b",
            r"\badmit\b",
            r"\bnative_decide\b",
            r"\bunsafe\b",
            r"\bpartial\b",
            r"@\[extern",
            r"@\[implemented_by",
            r"^\s*axiom\s+",
        ):
            assert not re.search(pat, code, re.M), f"Forbidden trust-base token {pat} in {lf}"

    ax_res = subprocess.run(
        [sys.executable, str(SCRIPTS_DIR / "check_readme_axioms.py")],
        cwd=str(REPO_ROOT),
        env={**os.environ, "RIGHT2SOLVE_SKIP_LIVE_LEAN": "1"},
        capture_output=True,
        text=True,
    )
    assert ax_res.returncode == 0, f"check_readme_axioms.py failed: {ax_res.stdout}\n{ax_res.stderr}"


def _parse_yaml_scalar(raw: str) -> object:
    val = raw.strip()
    if val == "[]":
        return []
    if val.startswith("[") and val.endswith("]"):
        inner = val[1:-1].strip()
        return [_parse_yaml_scalar(part) for part in inner.split(",")] if inner else []
    if val.startswith('"') and val.endswith('"'):
        return json.loads(val)
    if val.startswith("'") and val.endswith("'"):
        return val[1:-1]
    if val in ("true", "false"):
        return val == "true"
    if re.fullmatch(r"-?\d+", val):
        return int(val)
    return val


def _parse_minimal_yaml(text: str) -> dict[str, object]:
    """Pure-Python fallback parser for clean block YAML (mappings, lists, >- folded scalars)."""
    raw_lines = [ln for ln in text.splitlines() if ln.strip() and not ln.lstrip().startswith("#")]

    def _parse_block(idx: int, min_indent: int) -> tuple[object, int]:
        if idx >= len(raw_lines):
            return {}, idx
        indent = len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))
        if raw_lines[idx][indent:].startswith("- "):
            items: list[object] = []
            while idx < len(raw_lines):
                cur_ind = len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))
                if cur_ind < min_indent or cur_ind != indent:
                    break
                content = raw_lines[idx][cur_ind:]
                if not content.startswith("- "):
                    break
                rest = content[2:].strip()
                idx += 1
                m = re.match(r"^([A-Za-z0-9_]+)\s*:(.*)$", rest)
                if m and not (rest.startswith('"') or rest.startswith("'")):
                    item_dict: dict[str, object] = {}
                    k, v_str = m.group(1), m.group(2).strip()
                    if v_str in (">-", ">", "|-", "|"):
                        parts: list[str] = []
                        while idx < len(raw_lines) and (len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))) > cur_ind + 2:
                            parts.append(raw_lines[idx].strip())
                            idx += 1
                        item_dict[k] = " ".join(parts)
                    elif v_str:
                        item_dict[k] = _parse_yaml_scalar(v_str)
                    else:
                        child, idx = _parse_block(idx, cur_ind + 3)
                        item_dict[k] = child
                    while idx < len(raw_lines):
                        sub_ind = len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))
                        if sub_ind < cur_ind + 2:
                            break
                        sub_content = raw_lines[idx][sub_ind:]
                        if sub_content.startswith("- "):
                            break
                        sk, sv_str = sub_content.split(":", 1)
                        sk, sv_str = sk.strip(), sv_str.strip()
                        idx += 1
                        if sv_str in (">-", ">", "|-", "|"):
                            parts = []
                            while idx < len(raw_lines) and (len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))) > sub_ind:
                                parts.append(raw_lines[idx].strip())
                                idx += 1
                            item_dict[sk] = " ".join(parts)
                        elif sv_str:
                            item_dict[sk] = _parse_yaml_scalar(sv_str)
                        else:
                            child, idx = _parse_block(idx, sub_ind + 1)
                            item_dict[sk] = child
                    items.append(item_dict)
                else:
                    items.append(_parse_yaml_scalar(rest))
            return items, idx

        mapping: dict[str, object] = {}
        while idx < len(raw_lines):
            cur_ind = len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))
            if cur_ind < min_indent or cur_ind != indent:
                break
            content = raw_lines[idx][cur_ind:]
            if content.startswith("- "):
                break
            k, v_str = content.split(":", 1)
            k, v_str = k.strip(), v_str.strip()
            idx += 1
            if v_str in (">-", ">", "|-", "|"):
                parts = []
                while idx < len(raw_lines) and (len(raw_lines[idx]) - len(raw_lines[idx].lstrip(" "))) > cur_ind:
                    parts.append(raw_lines[idx].strip())
                    idx += 1
                mapping[k] = " ".join(parts)
            elif v_str:
                mapping[k] = _parse_yaml_scalar(v_str)
            else:
                child, idx = _parse_block(idx, cur_ind + 1)
                mapping[k] = child
        return mapping, idx

    parsed, _ = _parse_block(0, 0)
    assert isinstance(parsed, dict)
    return parsed


def _load_formalization_yaml(path: Path) -> dict[str, object]:
    """Load lean/formalization.yaml via PyYAML (direct or system Python) with stdlib fallback."""
    text = path.read_text(encoding="utf-8")
    try:
        import yaml  # type: ignore[import-untyped]

        loaded = yaml.safe_load(text)
        assert isinstance(loaded, dict)
        return dict(loaded)
    except ModuleNotFoundError:
        pass

    candidates: list[list[str]] = []
    for exe_name in ("python3", "python"):
        hit = shutil.which(exe_name)
        if hit and Path(hit).resolve() != Path(sys.executable).resolve():
            candidates.append([hit])
    if os.name == "nt":
        py_root = Path.home() / "AppData" / "Local" / "Programs" / "Python"
        if py_root.is_dir():
            for py_exe in sorted(py_root.glob("Python*/python.exe"), reverse=True):
                candidates.append([str(py_exe)])

    for cmd in candidates:
        proc = subprocess.run(
            [
                *cmd,
                "-c",
                "import json, sys, yaml; print(json.dumps(yaml.safe_load(open(sys.argv[1], encoding='utf-8'))))",
                str(path),
            ],
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            loaded = json.loads(proc.stdout)
            assert isinstance(loaded, dict)
            return dict(loaded)

    return _parse_minimal_yaml(text)


def _find_template_sentinels(obj: object, path: str = "$") -> list[str]:
    hits: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(_find_template_sentinels(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            hits.extend(_find_template_sentinels(v, f"{path}[{i}]"))
    elif isinstance(obj, str) and obj.lstrip().startswith("TEMPLATE"):
        hits.append(path)
    return hits


def test_formalization_yaml_palomar_v04_and_r6() -> None:
    form_path = REPO_ROOT / "lean" / "formalization.yaml"
    assert form_path.is_file()
    raw_bytes = form_path.read_bytes()
    assert b"\r\n" not in raw_bytes, "CRLF detected in lean/formalization.yaml"
    txt = raw_bytes.decode("utf-8")
    assert not re.search(r"0thernes\s+LLC", txt), "Forbidden LLC string in formalization.yaml"

    data = _load_formalization_yaml(form_path)
    # Also ensure our pure-Python fallback parses identically to PyYAML
    assert _parse_minimal_yaml(txt) == data

    # Palomar v0.4 required top-level fields & zero TEMPLATE sentinels
    assert data.get("version") == "v0.4"
    for req_top in ("project", "sources", "automation", "review"):
        assert req_top in data, f"Missing required Palomar v0.4 top-level key: {req_top}"
    assert _find_template_sentinels(data) == []

    # project: name, license, authors (list[str]), responsible_maintainers (list[str])
    project = data["project"]
    assert isinstance(project, dict)
    assert isinstance(project.get("name"), str) and project["name"].strip()
    assert project.get("license") == "Apache-2.0"
    for key in ("authors", "responsible_maintainers"):
        items = project.get(key)
        assert isinstance(items, list) and len(items) >= 1, f"project.{key} must be a non-empty list"
        assert all(isinstance(item, str) and item.strip() for item in items), (
            f"Palomar v0.4 requires project.{key} items to be plain non-empty strings, got {items!r}"
        )

    # repository: substantive-development must not include substantive_formalization
    repo_meta = data.get("repository")
    assert isinstance(repo_meta, dict)
    assert repo_meta.get("role") == "substantive-development"
    assert "substantive_formalization" not in repo_meta

    # classification: non-empty lists of non-empty strings
    classification = data.get("classification")
    assert isinstance(classification, dict)
    for ckey in ("arxiv", "msc2020"):
        citems = classification.get(ckey)
        assert isinstance(citems, list) and len(citems) >= 1
        assert all(isinstance(x, str) and x.strip() for x in citems)

    # sources: list of dicts with plain-string authors and relationship: other
    sources = data["sources"]
    assert isinstance(sources, list) and len(sources) >= 1
    assert sources[0].get("relationship") == "other"
    for idx, src in enumerate(sources):
        assert isinstance(src, dict)
        assert isinstance(src.get("title"), str) and src["title"].strip()
        assert src.get("relationship") in {
            "",
            "formalizes",
            "adapts",
            "independently-proves",
            "background",
            "other",
        }
        assert src.get("author_endorsement") in {
            "",
            "participated",
            "endorsed",
            "no-response",
            "not-contacted",
            "declined",
            "n/a",
            "other",
        }
        src_authors = src.get("authors")
        assert isinstance(src_authors, list) and len(src_authors) >= 1, (
            f"sources[{idx}].authors must be a non-empty list"
        )
        assert all(isinstance(a, str) and a.strip() for a in src_authors), (
            f"Palomar v0.4 requires sources[{idx}].authors items to be plain non-empty strings, got {src_authors!r}"
        )

    # status + main_results exact parity with comparator.json & AXIOMS_VERBATIM.txt
    status = data["status"]
    assert isinstance(status, dict)
    assert status.get("sorry_count") == 0
    assert status.get("sorry_in_definitions") == 0
    assert status.get("axioms") == ["propext", "Quot.sound"]

    comp = json.loads((REPO_ROOT / "lean" / "comparator.json").read_text(encoding="utf-8"))
    axioms_txt = (REPO_ROOT / "lean" / "AXIOMS_VERBATIM.txt").read_text(encoding="utf-8")
    main_results = status.get("main_results")
    assert isinstance(main_results, list) and len(main_results) == len(comp["theorem_names"])
    assert [r["declaration"] for r in main_results] == comp["theorem_names"]
    for res in main_results:
        assert isinstance(res, dict)
        assert res.get("file") == "lean/Solution.lean"
        assert res.get("sorry_count") == 0
        assert res.get("comparator_config") == "lean/comparator.json"
        decl = res["declaration"]
        res_axioms = res.get("axioms")
        assert isinstance(res_axioms, list)
        assert "Classical.choice" not in res_axioms
        if f"'{decl}' does not depend on any axioms" in axioms_txt:
            assert res_axioms == [], f"{decl} uses zero axioms in AXIOMS_VERBATIM.txt"
        else:
            assert f"'{decl}' depends on axioms: [propext, Quot.sound]" in axioms_txt
            assert res_axioms == ["propext", "Quot.sound"]

    # automation & review
    automation = data["automation"]
    assert isinstance(automation, dict)
    methods = automation.get("methods")
    assert isinstance(methods, list) and len(methods) >= 1
    for m in methods:
        assert isinstance(m, dict)
        assert m.get("method") in {"manual", "copilot", "agent", "autonomous", "other"}
        if "models" in m:
            assert isinstance(m["models"], list) and all(isinstance(x, str) for x in m["models"])
        if "prompting_notes" in m:
            assert isinstance(m["prompting_notes"], str)

    review = data["review"]
    assert isinstance(review, dict)
    assert isinstance(review.get("status"), str) and review["status"].strip()

    # R6 honesty guard: online Ubuntu bwrap CI & live public deployment must stay explicitly qualified,
    # and zero internal "Task N" build-plan jargon may leak into Palomar metadata.
    assert not re.search(r"\bTask\s+[1-9]\b", txt, re.I), "Internal Task N jargon in formalization.yaml"
    lowered = txt.lower()
    assert "web/src/lib/scoring.ts" in txt
    assert "pending_public_release" in lowered
    assert "bubblewrap" in lowered and "pending_public_release" in lowered
    assert "not externally peer reviewed" in lowered


def test_capture_hardening_and_axiom_tamper_verifier() -> None:
    import io
    import urllib.error
    import urllib.request

    from scripts.capture_web_forensics import (
        MAX_CAPTURE_BYTES,
        _AllowlistedRedirectHandler,
        _read_bounded,
        _validate_https_allowlist,
    )
    from scripts.check_readme_axioms import verify_axioms_text

    # 1. Bounded read cap (16 MiB) truncates cleanly without unbounded allocation
    assert MAX_CAPTURE_BYTES == 16 * 1024 * 1024
    small_data, small_trunc = _read_bounded(io.BytesIO(b"abc"), max_bytes=10)
    assert small_data == b"abc" and small_trunc is False
    cap_data, cap_trunc = _read_bounded(io.BytesIO(b"x" * 100), max_bytes=32)
    assert len(cap_data) == 32 and cap_trunc is True

    # 2. HTTPS & allowlist validation blocks scheme downgrade and off-host redirects
    _validate_https_allowlist("https://lefttosolve.com/")
    _validate_https_allowlist("https://wiki.lefttosolve.com/api/info")
    for bad_url in (
        "http://lefttosolve.com/",
        "https://evil.example.com/",
        "https://127.0.0.1/",
        "file:///etc/passwd",
    ):
        with pytest.raises(urllib.error.URLError):
            _validate_https_allowlist(bad_url)

    handler = _AllowlistedRedirectHandler()
    orig_req = urllib.request.Request("https://lefttosolve.com/")
    with pytest.raises(urllib.error.URLError):
        handler.redirect_request(orig_req, None, 302, "Found", {}, "https://evil.example.com/steal")
    with pytest.raises(urllib.error.URLError):
        handler.redirect_request(orig_req, None, 302, "Found", {}, "http://lefttosolve.com/downgrade")

    # 3. Axiom verifier actively rejects sorryAx and arbitrary custom axioms even on single-theorem output
    with pytest.raises(AssertionError, match="sorryAx"):
        verify_axioms_text(
            "'tamper_sorry' depends on axioms: [propext, sorryAx, Quot.sound]\n",
            expected_count=None,
        )
    with pytest.raises(AssertionError, match="bogus_tamper_axiom"):
        verify_axioms_text(
            "'tamper_axiom' depends on axioms: [bogus_tamper_axiom]\n",
            expected_count=None,
        )
    for empty_out in ("", "   \n\t\n"):
        with pytest.raises(AssertionError, match="No audited axiom lines found"):
            verify_axioms_text(empty_out, expected_count=None)
