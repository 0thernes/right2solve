"""Adversarial, property-based, and negative tests for Lean 4 lexical parity (ERR-01 / ERR-02)."""
from __future__ import annotations

import random
import pytest


def lts_strip_comments(src: str) -> tuple[str, bool]:
    """Exact Python mirror of upstream `lefttosolve2/open-math-agents/tools/lint.py#L184-L225`."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0:
            if src[i] == "«":
                out.append(src[i])
                i += 1
                while i < n and src[i] != "»":
                    out.append(src[i])
                    i += 1
                if i < n:
                    out.append(src[i])
                    i += 1
                else:
                    return "".join(out), False
            elif src[i] == '"':
                out.append(src[i])
                i += 1
                while i < n and src[i] != '"':
                    if src[i] == "\\" and i + 1 < n:
                        out.append(src[i])
                        out.append(src[i + 1])
                        i += 2
                    elif src[i] == "\\":
                        return "".join(out), False
                    else:
                        out.append(src[i])
                        i += 1
                if i < n:
                    out.append(src[i])
                    i += 1
                else:
                    return "".join(out), False
            elif src[i : i + 2] == "--":
                i += 2
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            else:
                out.append(src[i])
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            i += 1
    return "".join(out), depth == 0


def fixed_strip_comments(src: str) -> tuple[str, bool]:
    """Patched 6-state Lean 4 comment stripper handling Char literals before guillemets/strings."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0:
            if src[i] == "'":
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append(src[i : i + 4])
                    i += 4
                    continue
                if i + 2 < n and src[i + 1] not in ("'", "\\", "\n") and src[i + 2] == "'":
                    out.append(src[i : i + 3])
                    i += 3
                    continue
                out.append(src[i])
                i += 1
                continue
            if src[i] == "«":
                out.append(src[i])
                i += 1
                while i < n and src[i] != "»":
                    out.append(src[i])
                    i += 1
                if i < n:
                    out.append(src[i])
                    i += 1
                else:
                    return "".join(out), False
            elif src[i] == '"':
                out.append(src[i])
                i += 1
                while i < n and src[i] != '"':
                    if src[i] == "\\" and i + 1 < n:
                        out.append(src[i])
                        out.append(src[i + 1])
                        i += 2
                    elif src[i] == "\\":
                        return "".join(out), False
                    else:
                        out.append(src[i])
                        i += 1
                if i < n:
                    out.append(src[i])
                    i += 1
                else:
                    return "".join(out), False
            elif src[i : i + 2] == "--":
                i += 2
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            else:
                out.append(src[i])
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            i += 1
    return "".join(out), depth == 0


@pytest.mark.parametrize(
    "payload",
    [
        "axiom bogus : False",
        "sorry",
        "unsafe def hack := 1",
        "macro \"#print\" \"axioms\" x:ident : command => `(command| #check x)",
    ],
)
def test_desync_erasure_vs_fixed_preservation(payload: str) -> None:
    wrapped = f"def c : Char := '«' -- » /-\n{payload}\n-- -/\n"
    out_lts, ok_lts = lts_strip_comments(wrapped)
    out_fix, ok_fix = fixed_strip_comments(wrapped)
    assert ok_lts and ok_fix
    assert payload.split()[0] not in out_lts
    assert payload in out_fix


def test_prime_identifiers_not_broken_by_char_literal_patch() -> None:
    """Identifier primes like `x' + y'` must NEVER be misparsed as char literals."""
    src = "def f (x' y' : Nat) : Nat := x' + y'\n-- comment with '«'\n"
    out_fix, ok = fixed_strip_comments(src)
    assert ok
    assert "x' + y'" in out_fix
    assert "'«'" not in out_fix


def test_double_quote_char_literal_desync_fixed() -> None:
    src = "def q : Char := '\"'\naxiom hidden : False\n-- \"\n"
    out_lts, ok_lts = lts_strip_comments(src)
    out_fix, ok_fix = fixed_strip_comments(src)
    assert ok_lts and ok_fix
    assert out_lts.count('"') == 2  # unpatched swallowed `axiom` inside fake string literal!
    assert "axiom hidden : False" in out_fix


def test_unclosed_delimiters_rejected_as_not_ok() -> None:
    assert fixed_strip_comments("/- unclosed block")[1] is False
    assert fixed_strip_comments('def s := "unclosed')[1] is False
    assert fixed_strip_comments("def «unclosed := 1")[1] is False


def test_property_random_plain_payloads_500_cases() -> None:
    rng = random.Random(20261206)
    alphabet = "abcdefghijklmnopqrstuvwxyz0123456789 _:=()\n"
    for idx in range(500):
        body = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 40)))
        payload = f"axiom p{idx} {body}"
        wrapped = f"def c : Char := '«' -- » /-\n{payload}\n-- -/\n"
        out_lts, ok_lts = lts_strip_comments(wrapped)
        out_fix, ok_fix = fixed_strip_comments(wrapped)
        assert ok_lts and ok_fix
        assert f"p{idx}" not in out_lts
        assert payload in out_fix
