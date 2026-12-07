"""6-Way Bit-Exact Differential Oracle & Mathematical Invariant Tests."""
from __future__ import annotations

import json
import pathlib
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_oracle  # noqa: E402


def test_six_way_polyglot_bit_exact_parity() -> None:
    report = verify_oracle.run_six_way_cross_check()
    assert report["six_way_parity"] == "BIT_EXACT_PASS"
    assert len(report["engines"]) == 6


def test_n2_n3_n4_digraph_phase_transition_exact() -> None:
    census = json.loads((ROOT / "data" / "digraph_n5_census.json").read_text(encoding="utf-8"))
    dc = census["digraph_census"]
    assert dc["n2"] == {"total": 4, "strongly_connected": 1, "strictly_rhp": 1, "exact_imag_only": 0, "strictly_open_lhp": 0}
    assert dc["n3"] == {"total": 64, "strongly_connected": 18, "strictly_rhp": 18, "exact_imag_only": 0, "strictly_open_lhp": 0}
    assert dc["n4"]["total"] == 4096
    assert dc["n4"]["strongly_connected"] == 1606
    assert dc["n4"]["strictly_rhp"] == 1600
    assert dc["n4"]["exact_imag_only"] == 6
    assert dc["n4"]["strictly_open_lhp"] == 0
    assert dc["n4"]["imag_by_edges"] == {"4": 6}


def test_n5_exhaustive_census_conservation() -> None:
    census = json.loads((ROOT / "data" / "digraph_n5_census.json").read_text(encoding="utf-8"))
    n5 = census["digraph_census"]["n5"]
    assert n5 is not None
    assert n5["total_digraphs"] == 1_048_576
    assert n5["strongly_connected"] == (
        n5["strictly_rhp"] + n5["exact_imag_only"] + n5["strictly_open_lhp"]
    )
    # C_5 has 4! = 24 labeled cycles, all strictly open-LHP
    assert n5["strictly_open_lhp"] >= 24
    assert n5["open_lhp_by_edges"]["5"] == 24
    assert n5["fast_vs_exact_cross_checked"] >= 500


def test_directed_cycle_closed_form_2_to_12() -> None:
    census = json.loads((ROOT / "data" / "digraph_n5_census.json").read_text(encoding="utf-8"))
    for row in census["directed_cycles"]:
        k = row["k"]
        assert row["n_lhp"] == 2 * ((k - 1) // 4)
        assert row["n_imag"] == (2 if k % 4 == 0 else 0)
        assert row["mult_zero"] + row["n_rhp"] + row["n_imag"] + row["n_lhp"] == 2 * k


def test_mo298064_all_26_primes_dichotomy() -> None:
    census = json.loads((ROOT / "data" / "digraph_n5_census.json").read_text(encoding="utf-8"))
    rows = census["mo298064_m2_primes_le_101"]
    assert len(rows) == 26
    for r in rows:
        p = r["p"]
        if p == 2:
            assert (r["s0_r1"], r["s1_r1"], r["s0_r2"], r["s1_r2"]) == (1, 2, 2, 2)
        elif p % 4 == 3:
            assert (r["s0_r1"], r["s1_r1"], r["s0_r2"], r["s1_r2"]) == (0, p + 1, p * p - 1, p * p - p - 1)
        else:
            assert (r["s0_r1"], r["s1_r1"], r["s0_r2"], r["s1_r2"]) == (2 * (p - 1), p - 1, (p - 1) ** 2, p * p - p + 1)


def test_negative_cauchy_sturm_sensitivity() -> None:
    """Mutation/negative test: flipping sign of C_4 polynomial root must change classification."""
    # (s - 1)^2 = s^2 - 2s + 1 has 2 roots with Re(s) > 0 => n_lhp = 2 (Re(lambda) < 0)
    # P(lambda) = (lambda + 1)^2 = lambda^2 + 2 lambda + 1 => R(s) = s^2 - 2s + 1
    triad_bad = verify_oracle.classify_charpoly_exact([1, 2, 1])
    assert triad_bad == {"mult_zero": 0, "n_rhp": 0, "n_imag": 0, "n_lhp": 2}
    # P(lambda) = (lambda - 1)^2 = lambda^2 - 2 lambda + 1 => R(s) = s^2 + 2s + 1
    triad_good = verify_oracle.classify_charpoly_exact([1, -2, 1])
    assert triad_good == {"mult_zero": 0, "n_rhp": 2, "n_imag": 0, "n_lhp": 0}
    # P(lambda) = lambda^2 + 1 => pure imaginary ±i
    triad_imag = verify_oracle.classify_charpoly_exact([1, 0, 1])
    assert triad_imag == {"mult_zero": 0, "n_rhp": 0, "n_imag": 2, "n_lhp": 0}
    with pytest.raises(ZeroDivisionError):
        verify_oracle.poly_div_rem([verify_oracle.Fraction(1)], [])
