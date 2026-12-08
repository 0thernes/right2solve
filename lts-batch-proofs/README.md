# LeftToSolve Formalization Engine (`@0thernes`)

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), `0_0@0thernes.art`)
- **Target Platform:** [LeftToSolve](https://lefttosolve.com) (`lefttosolve2/open-math-agents`, `[batch]` PR workflow up to `BATCH_MAX = 200` files via `tools/batch_pr.sh`)
- **Pinned Toolchain:** `leanprover/lean4:v4.33.1` + `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Dual License:** Code and Lean proofs under `Apache-2.0` (`LICENSE`); documentation, tables, and errata notes under `CC-BY-4.0` (`LICENSE-DOCS`).

## Contents

- `TOP100_CANDIDATES.md` / `TOP100_CANDIDATES.json` — 100 live-unsolved LeftToSolve candidates ranked by proofs-per-hour and Scoring v2 points (`3,026` total potential points), filtered against `54,644` solved IDs + Step-0 exclusions.
- `VERIFIED_TABLE.md` — Complete Rule 1–6 Running Proof Ledger with exact `type_of%` statement-match verification, literature citations, adversarial self-checks, verbatim `#print axioms` receipts, and honestly audited statement-trivialization errata (`mo-149397`, `mo-194855`, `oeis-a389614`, `oeis-a396354`, `oeis-a327035`, `mse-3040258`).
- `batch_pr_manifest.json` — Clean non-colliding `[batch]` PR manifest (`8` fresh unsolved proofs = `233` Scoring v2 points, excluding `mo-514052` and `mo-298479` which are already present on upstream `main` despite live API lag).
- `proofs/` — 10 self-contained Lean 4.33.1 + Mathlib proofs (`10/10` passing upstream `tools/lint.py`, root-namespace statement guard, and standard axiom audit `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `native_decide`).
- `scripts/check_proof.py` — Exact local LTS verifier (runs upstream `tools/lint.py` + direct `lean.exe -j 1` with root-namespace statement guard and strict axiom audit).
- `scripts/render_table.py` — Generates `VERIFIED_TABLE.md` and `batch_pr_manifest.json` from `results/verified_proofs.json`.
- `tests/test_engine.py` — Automated pytest integrity, axiom hygiene, Top-100 uniqueness, and zero-LLC checks.

## Manual `[batch]` PR Submission Instructions (for `@0thernes`)

Nothing is auto-submitted to external repositories. To submit the `8` fresh non-colliding proofs (`233` Scoring v2 points) to `lefttosolve2/open-math-agents` as one `[batch]` PR:

1. Authenticate `gh` locally: `gh auth login -h github.com`
2. Fork/clone `lefttosolve2/open-math-agents` cleanly and run `tools/oma.sh setup`.
3. Copy the 8 files listed in `batch_pr_manifest.json` (`mo-506150.lean`, `mo-265088.lean`, `mo-435725.lean`, `mse-3626640.lean`, `mse-2271294.lean`, `mse-4781908.lean`, `mse-122690.lean`, `mse-4782732.lean`) into `proofs/` of your fork.
4. Run `tools/batch_pr.sh` (or open one `[batch]` PR titled `[batch] 8 verified MathOverflow/MSE proofs & disproofs (@0thernes)`).
