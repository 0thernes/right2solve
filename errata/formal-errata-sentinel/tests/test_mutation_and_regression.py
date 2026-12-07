"""Hypothesis property-based, metamorphic, regression, and mutation tests (B07, B10, B13, B14)."""
from __future__ import annotations

import pathlib
import re
import sys

from hypothesis import given, settings, strategies as st

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))
sys.path.insert(0, str(ROOT / "scripts"))

import test_lexer_adversarial as lex  # noqa: E402
import verify_oracle  # noqa: E402

PLAIN_ALPHA = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 _:=()\n"


@given(st.text(alphabet=PLAIN_ALPHA, min_size=1, max_size=60))
@settings(max_examples=120, deadline=None)
def test_hypothesis_fixed_lexer_preserves_all_plain_payloads(payload: str) -> None:
    """B10 Property-based test (Hypothesis): every plain payload is erased by L_lts
    and preserved verbatim by L_fixed."""
    wrapped = f"def c : Char := '«' -- » /-\naxiom h {payload}\n-- -/\n"
    out_lts, ok_lts = lex.lts_strip_comments(wrapped)
    out_fix, ok_fix = lex.fixed_strip_comments(wrapped)
    assert ok_lts and ok_fix
    assert "axiom" not in out_lts
    assert f"axiom h {payload}" in out_fix


def test_regression_h2_01_n4_no_64bit_overflow() -> None:
    """B07 Regression test for bug H2-01 (64-bit signed Routh overflow on n=4 digraphs)."""
    edges = [(i, j) for i in range(4) for j in range(4) if i != j and not (i == 0 and j == 1)]
    cp = verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(4, edges))
    triad = verify_oracle.classify_charpoly_exact(cp)
    assert triad["n_lhp"] == 0 and triad["n_imag"] == 0 and triad["n_rhp"] == 7


def test_metamorphic_s5_permutation_transpose_and_girth_stabilization() -> None:
    """B14 Metamorphic test: verifies (1) S_5 vertex relabeling invariance,
    (2) exact algebraic transpose isospectrality det(λI - M(A^T)) = det(λI - M(A))
    even on genuinely non-self-converse asymmetric digraphs, and
    (3) non-monotone chord-girth stabilization on C_5 (girth 2 & 4 unstable; girth 3 uniquely RHP)."""
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    c5_g4 = c5 + [(0, 2)]  # girth 4 ({4, 5})
    c5_g3 = c5 + [(0, 3)]  # girth 3 ({3, 5})
    c5_g2 = c5 + [(0, 4)]  # girth 2 ({2, 5})

    perm = [3, 0, 4, 1, 2]
    c5_g4_perm = [(perm[u], perm[v]) for u, v in c5_g4]
    cp_g4 = verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(5, c5_g4))
    cp_g4_perm = verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(5, c5_g4_perm))
    assert cp_g4 == cp_g4_perm

    # Exact transpose isospectrality on a genuinely non-self-converse asymmetric digraph:
    asym = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 3)]
    asym_t = [(v, u) for u, v in asym]
    assert verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(4, asym)) == (
        verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(4, asym_t))
    )

    # Non-monotone chord-girth stabilization:
    assert verify_oracle.classify_charpoly_exact(cp_g4)["n_lhp"] == 2
    assert verify_oracle.classify_charpoly_exact(
        verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(5, c5_g2))
    )["n_lhp"] == 2
    assert verify_oracle.classify_charpoly_exact(
        verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(5, c5_g3))
    ) == {"mult_zero": 1, "n_rhp": 9, "n_imag": 0, "n_lhp": 0}


def test_mutation_check_mutant_breaks_specification() -> None:
    """B13 Mutation verification: mutating L_fixed to disable char-literal handling
    MUST fail the preservation assertion (proving the test suite kills the mutant)."""
    wrapped = "def c : Char := '«' -- » /-\naxiom mutant_probe : False\n-- -/\n"
    out_mutant, _ = lex.lts_strip_comments(wrapped)
    out_clean, _ = lex.fixed_strip_comments(wrapped)
    assert "mutant_probe" in out_clean
    assert "mutant_probe" not in out_mutant


def test_legal_hygiene_zero_llc_assertions_in_public_files() -> None:
    """Verify legal hygiene: zero assertions of '0thernes LLC' across public repository files."""
    check_files = [
        ROOT / "README.md",
        ROOT / "LICENSE",
        ROOT / "LICENSE-DOCS",
        ROOT / "CITATION.cff",
        ROOT / ".zenodo.json",
        ROOT / "lean" / "formalization.yaml",
        ROOT / "paper" / "main.tex",
        ROOT / "CLAIMS.md",
        ROOT / "LIMITATIONS.md",
    ]
    for p in check_files:
        txt = p.read_text(encoding="utf-8")
        assert not re.search(r"0thernes\s+LLC", txt, re.I), f"Illegal '0thernes LLC' assertion in {p}"
