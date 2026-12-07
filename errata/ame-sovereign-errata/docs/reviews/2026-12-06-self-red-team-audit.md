# Self Red-Team Audit Review (2026-12-06)

- **Reviewer:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)
- **Scope:** Full adversarial red-team review of `lts-errata-ame-sovereign` (`v1.0.0`) against Build Standard v1.2.0, Playbook v1.3, epistemic honesty boundaries, and responsible-disclosure hygiene.
- **Note:** This is a rigorous author self-red-team audit, **not** independent external peer review.

## Real Findings Caught & Resolved During Hardening

| Finding ID | Taxonomy Class | Defect Discovered | Root Cause | Resolution & Regression Lock |
|------------|----------------|-------------------|------------|------------------------------|
| RT-01 | `hole` | Public `HARDENING_INDEX.md` and `outreach/EMAIL_DRAFTS.md` echoed raw private-disclosure scan marker strings | `harden_3x1000.py` printed forbidden regex tokens verbatim into the markdown index | Replaced table descriptions with human-readable labels, built scanner tokens dynamically, removed private path filename from `EMAIL_DRAFTS.md`; locked by `test_zero_private_security_payload_leak` |
| RT-02 | `bug` | `H0454` falsely failed when QGTL achieved exact `max_orth_dev == 0.0` | Python truthiness bug `(qgtl.get("max_orth_dev") or 1.0)` treated `0.0` as falsy | Replaced with explicit `is not None` guard across `H0452`, `H0454`, `H0455` |
| RT-03 | `error` | Multi-Python subprocess crash (`init_sys_streams`) when `uv`-managed Python 3.13 launched Python 3.9 `pytest` / `jsonschema` | Inherited `PYTHONHOME`/`PYTHONPATH` pointed Python 3.9 at Python 3.13 stdlib | Stripped `PYTHON*` env vars in `scripts/verify_all.py` and `scripts/harden_3x1000.py` |
| RT-04 | `error` | `eshkol-run -r` silently exited in 59 ms when launched from a trimmed IDE shell PATH | Missing MinGW UCRT / runtime DLL directory on minimal process PATH | Added dynamic Windows Machine+User `PATH` merge via `winreg` in `scripts/run_polyglot_stack.py` |
| RT-05 | `conflict` | Cross-doc metric parity gaps (`206` A357127 counterexamples and `71/512` Moonlab tampered control absent from `README.md`) | Summary prose omitted two headline metrics present in `paper/main.tex` and `CLAIMS.md` | Added both verified metrics to `README.md`; enforced by `H0941`–`H0960` |
| RT-06 | `issue` | Typographic `--` en-dash ligature in TeX prose (`--` rendered as en-dash instead of Lean comment `--`) and BibTeX lowercase `euler` | Standard LaTeX ligature & BibTeX title-casing rules | Replaced with `-{}-` in `paper/main.tex` and `{Euler}` in `paper/refs.bib`; verified via full 11-page rendered PNG visual inspection |
| RT-07 | `concern` | Missing live UndefinedBehaviorSanitizer (`-fsanitize=undefined`) and Hypothesis property-based test coverage | Initial test suite covered deterministic + differential tests only | Added live `zig cc -fsanitize=undefined` UBSan check to `scripts/run_polyglot_stack.py` and 3 `@given(...)` Hypothesis property tests to `tests/test_all.py` |

## Epistemic Boundary Audit Verdict

- Parent open AME existence conjectures (`AME(10,6)`, `AME(11,3)`, `AME(8,6)`, `AME(11,6)`): explicitly stated as **open** everywhere (`README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `paper/main.tex`, `outreach/`).
- Classical differential stack (Moonlab, QGTL, QRNG, Eshkol): explicitly marked **outside the Lean trust base** and **classical / non-quantum-random** everywhere.
- Author & legal hygiene: `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`), zero unauthorized corporate affiliations, dual `Apache-2.0` / `CC-BY-4.0` licensing.
