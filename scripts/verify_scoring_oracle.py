# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

"""Exact integer and fractions.Fraction oracle matching Lean 4.35.0 Right2SolveScoring."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCORECARD_PATH = REPO_ROOT / "data" / "scorecard.json"


NON_NEG_INT_FIELDS = (
    "frozen_pdfs",
    "dois",
    "swhids",
    "confirmed_research",
    "reviewed_total",
    "flagged_bogus",
    "independent_kernels",
    "zero_mathlib_pct",
    "choice_free_pct",
    "proved_theorems",
    "oracle_languages",
    "fair4rs_passed",
    "raw_catalog_proofs",
    "confirmed_oeis_forum",
    "nine_day_prs",
)

UPPER_BOUND_FIELDS = {
    "zero_mathlib_pct": 100,
    "choice_free_pct": 100,
    "fair4rs_passed": 16,
}


def _validate_entity_metrics(e: dict[str, Any]) -> None:
    """Validate non-negativity, percentage/checklist caps, and reviewed >= flagged."""
    for field in NON_NEG_INT_FIELDS:
        val = e[field]
        if isinstance(val, bool) or not isinstance(val, int) or val < 0:
            raise ValueError(f"{field} must be a non-negative integer, got {val!r}")
    for field, cap in UPPER_BOUND_FIELDS.items():
        if e[field] > cap:
            raise ValueError(f"{field} ({e[field]}) exceeds upper bound {cap}")
    if e["reviewed_total"] < e["flagged_bogus"]:
        raise ValueError(
            f"reviewed_total ({e['reviewed_total']}) < flagged_bogus ({e['flagged_bogus']})"
        )


def nat_log2(x: int) -> int:
    """Exact parity with Lean 4.35.0 Nat.log2 (0 for x <= 1, floor(log2(x)) for x >= 2)."""
    if x <= 1:
        return 0
    return x.bit_length() - 1


def compute_entity_scores(e: dict[str, Any]) -> dict[str, int]:
    """Entity-blind pure-integer scoring formula in tenths [0..1000]."""
    _validate_entity_metrics(e)
    frozen_pdfs = int(e["frozen_pdfs"])
    dois = int(e["dois"])
    swhids = int(e["swhids"])
    has_orcid = bool(e["has_orcid"])
    confirmed_research = int(e["confirmed_research"])
    reviewed_total = int(e["reviewed_total"])
    flagged_bogus = int(e["flagged_bogus"])

    fidelity_pts = (
        0
        if reviewed_total == 0
        else ((reviewed_total - flagged_bogus) * 200) // reviewed_total
    )
    asoi = (
        min(250, frozen_pdfs * 25)
        + min(100, dois * 10)
        + min(100, swhids * 10)
        + (50 if has_orcid else 0)
        + min(300, confirmed_research * 35)
        + fidelity_pts
    )

    proved_theorems = int(e["proved_theorems"])
    fvtai = (
        min(250, int(e["independent_kernels"]) * 42)
        + (int(e["zero_mathlib_pct"]) * 150) // 100
        + (int(e["choice_free_pct"]) * 100) // 100
        + min(200, (nat_log2(proved_theorems + 1) * 200) // 18)
        + (100 if e["has_palomar_tamper"] else 0)
        + (100 if e["has_nonvacuity_adversarial"] else 0)
        + (50 if e["zero_native_custom_ax"] else 0)
        + (50 if e["auto_implicit_false"] else 0)
    )

    rsei = (
        min(250, int(e["oracle_languages"]) * 32)
        + (100 if e["has_slsa"] else 0)
        + (75 if e["has_rfc3161"] else 0)
        + (75 if e["has_ots"] else 0)
        + (int(e["fair4rs_passed"]) * 250) // 16
        + (125 if e["has_claims_ledger"] else 0)
        + (125 if e["has_prereg_limits"] else 0)
    )

    rcti = (
        min(400, (int(e["raw_catalog_proofs"]) * 400) // 2027)
        + min(350, (int(e["confirmed_oeis_forum"]) * 350) // 586)
        + min(250, (int(e["nine_day_prs"]) * 250) // 2027)
    )

    return {"asoi": asoi, "fvtai": fvtai, "rsei": rsei, "rcti": rcti}


def fraction_cross_check(e: dict[str, Any]) -> dict[str, int]:
    """Independent exact rational floor computation via fractions.Fraction."""
    _validate_entity_metrics(e)
    rev = int(e["reviewed_total"])
    flg = int(e["flagged_bogus"])
    fid = 0 if rev == 0 else int(Fraction((rev - flg) * 200, rev))
    asoi = (
        min(250, int(e["frozen_pdfs"]) * 25)
        + min(100, int(e["dois"]) * 10)
        + min(100, int(e["swhids"]) * 10)
        + (50 if e["has_orcid"] else 0)
        + min(300, int(e["confirmed_research"]) * 35)
        + fid
    )
    fvtai = (
        min(250, int(e["independent_kernels"]) * 42)
        + int(Fraction(int(e["zero_mathlib_pct"]) * 150, 100))
        + int(Fraction(int(e["choice_free_pct"]) * 100, 100))
        + min(200, int(Fraction(nat_log2(int(e["proved_theorems"]) + 1) * 200, 18)))
        + (100 if e["has_palomar_tamper"] else 0)
        + (100 if e["has_nonvacuity_adversarial"] else 0)
        + (50 if e["zero_native_custom_ax"] else 0)
        + (50 if e["auto_implicit_false"] else 0)
    )
    rsei = (
        min(250, int(e["oracle_languages"]) * 32)
        + (100 if e["has_slsa"] else 0)
        + (75 if e["has_rfc3161"] else 0)
        + (75 if e["has_ots"] else 0)
        + int(Fraction(int(e["fair4rs_passed"]) * 250, 16))
        + (125 if e["has_claims_ledger"] else 0)
        + (125 if e["has_prereg_limits"] else 0)
    )
    rcti = (
        min(400, int(Fraction(int(e["raw_catalog_proofs"]) * 400, 2027)))
        + min(350, int(Fraction(int(e["confirmed_oeis_forum"]) * 350, 586)))
        + min(250, int(Fraction(int(e["nine_day_prs"]) * 250, 2027)))
    )
    return {"asoi": asoi, "fvtai": fvtai, "rsei": rsei, "rcti": rcti}


def ormec1000(s: dict[str, int], wA: int, wF: int, wR: int, wC: int) -> int:
    """Compute weighted ORMEC in thousandths [0..100000] for wA+wF+wR+wC == 100."""
    for label, w in (("wA", wA), ("wF", wF), ("wR", wR), ("wC", wC)):
        if isinstance(w, bool) or not isinstance(w, int) or w < 0:
            raise ValueError(f"{label} must be a non-negative integer, got {w!r}")
    if wA + wF + wR + wC != 100:
        raise ValueError(f"Weights must sum to 100, got {wA + wF + wR + wC}")
    for key in ("asoi", "fvtai", "rsei", "rcti"):
        val = s[key]
        if isinstance(val, bool) or not isinstance(val, int) or not (0 <= val <= 1000):
            raise ValueError(f"Score {key} must be in [0, 1000], got {val!r}")
    return wA * s["asoi"] + wF * s["fvtai"] + wR * s["rsei"] + wC * s["rcti"]


def verify_exhaustive_simplex(
    entities: list[dict[str, Any]], max_wc: int = 50
) -> dict[str, Any]:
    """Exhaustively check every integer (wA,wF,wR,wC) with sum=100 and wC<=max_wc."""
    by_id = {e["id"]: compute_entity_scores(e) for e in entities}
    if "othernes" not in by_id:
        raise ValueError("Missing 'othernes' in entities")
    oth = by_id["othernes"]
    others = [(eid, sc) for eid, sc in by_id.items() if eid != "othernes"]

    checked = 0
    failures: list[dict[str, Any]] = []
    min_margin = 10**9

    for wC in range(0, max_wc + 1):
        rem = 100 - wC
        for wA in range(0, rem + 1):
            for wF in range(0, rem - wA + 1):
                wR = rem - wA - wF
                checked += 1
                o_val = ormec1000(oth, wA, wF, wR, wC)
                for eid, sc in others:
                    l_val = ormec1000(sc, wA, wF, wR, wC)
                    margin = o_val - l_val
                    if margin < min_margin:
                        min_margin = margin
                    if margin <= 0:
                        failures.append(
                            {
                                "weights": (wA, wF, wR, wC),
                                "entity": eid,
                                "othernes": o_val,
                                "other": l_val,
                            }
                        )

    return {
        "checked_points": checked,
        "max_wc": max_wc,
        "min_margin": min_margin,
        "failures": failures,
    }


def main() -> int:
    scorecard = json.loads(SCORECARD_PATH.read_text(encoding="utf-8"))
    entities = scorecard["entities"]
    stored_scores = {s["entity_id"]: s for s in scorecard["scores"]}

    for e in entities:
        sc = compute_entity_scores(e)
        fr = fraction_cross_check(e)
        if sc != fr:
            raise AssertionError(f"Fraction mismatch on {e['id']}: {sc} != {fr}")
        for k, v in sc.items():
            if not (0 <= v <= 1000):
                raise AssertionError(f"Out of bounds {e['id']}.{k}={v}")
        std = ormec1000(sc, 30, 30, 25, 15)
        st = stored_scores[e["id"]]
        if (st["asoi"], st["fvtai"], st["rsei"], st["rcti"], st["ormec1000"]) != (
            sc["asoi"],
            sc["fvtai"],
            sc["rsei"],
            sc["rcti"],
            std,
        ):
            raise AssertionError(f"Stored score mismatch for {e['id']}")

    simplex = verify_exhaustive_simplex(entities, max_wc=50)
    if simplex["failures"]:
        raise AssertionError(f"Simplex dominance failures: {simplex['failures'][:3]}")

    jleguina_rcti = stored_scores["jleguina"]["rcti"]
    othernes_rcti = stored_scores["othernes"]["rcti"]
    if not (jleguina_rcti > othernes_rcti):
        raise AssertionError(
            f"Expected honest loss at wC=100: jleguina ({jleguina_rcti}) > othernes ({othernes_rcti})"
        )

    print(
        f"PASS: 15/15 Fraction parity verified; exhaustive simplex wC<=50 "
        f"({simplex['checked_points']:,} integer weight vectors, min_margin={simplex['min_margin']}); "
        f"honest boundary at wC=100 jleguina={jleguina_rcti*100} > othernes={othernes_rcti*100}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
