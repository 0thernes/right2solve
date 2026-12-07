#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate all 10 polite, scholarly, commit-pinned GitHub issue drafts in outreach/github_issues/."""

from __future__ import annotations

from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "outreach" / "github_issues"
COMMIT = "9db35619ffed296f7d6feac02667428f597e31d8"

ISSUES = {
    "01_erratum_mo107437_golfing_overwrite.md": f"""# Erratum & Non-Degenerate Repair: `mo-107437` Post-Review Golfing Overwrite

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Problem ID:** `mo-107437` (`statements/mo-107437.lean`, `proofs/mo-107437.lean`)
- **Attribution / Context:** Credit `@koolkao` (wiki decl credit), `@Cameron-Lyons`, PR #35021
- **Audit Taxonomy Class:** `bug` (post-review proof-golfing overwrite causing `open_review.json` desync)

## Summary
`content/open_review.json` lists `mo-107437` as `"confirmed"` based on a non-degenerate directed 4-cycle (`C_4`) counterexample. However, at commit `{COMMIT}`, `proofs/mo-107437.lean` uses the degenerate `1 x 1` zero matrix (`0 : Matrix (Fin 1) (Fin 1) ℝ`), which vacuously satisfies the 0–1 and strong-connectivity predicates only because `n = 1` has no distinct vertices.

## Machine-Checked Non-Degenerate Repair
We provide a complete, drop-in Lean 4.33.1 Mathlib repair (`lean-bridge/MO107437_NonDegenerateRepair.lean`) restoring the genuine strongly connected, loop-free directed 4-cycle `C_4` (`n = 4`) with exact eigenvector `v = (-i, 1, i, -1 | 1, i, -1, -i)` for eigenvalue `λ = i` (`Re(i) = 0`), verified with zero `sorryAx` and standard axioms `[propext, Classical.choice, Quot.sound]`.

Additionally, our zero-Mathlib Lean 4.35.0 module (`lean/LTSAudit/CycleBlockSpectrum.lean`) proves the complete constructive Hermite–Biehler / Routh–Hurwitz spectral phase transition for all directed cycles `C_n` (`n ≥ 2`): `C_2, C_3` strictly stable, `C_4` critical (`λ = ±i`), and all `C_n` (`n ≥ 5`) strictly unstable.

## Suggested Upstream Actions
1. Replace `proofs/mo-107437.lean` with the non-degenerate `C_4` proof (or tighten `statements/mo-107437.lean` to require `2 ≤ n` and loop-free edges `∀ i, A i i = 0`).
2. Pin `content/open_review.json` entries to reviewed proof blob hashes so future golfing PRs cannot silently swap reviewed constructions for degenerate witnesses.
""",
    "02_erratum_oeis_a357127_golfing_and_conj1.md": f"""# Erratum, Non-Degenerate Refutation & Universal Conjecture 1 Proof: `oeis-a357127`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Problem ID:** `oeis-a357127` (`statements/oeis-a357127.lean`, `proofs/oeis-a357127.lean`)
- **Attribution / Context:** Credit `@agchua` (wiki credit), `@nikkkitp`, `@xyzzyy`, PR #24312
- **Audit Taxonomy Class:** `bug` (post-review proof-golfing overwrite to vacuous witness)

## Summary
At commit `{COMMIT}`, `proofs/oeis-a357127.lean` refutes Bouras's Conjecture 2 on OEIS A357127 via the degenerate pair `(n, m) = (2, 3)` where `a(2) = a(3) = 1` (not a prime factor exceeding `n`), whereas `content/open_review.json` describes the non-degenerate twin pair `(35, 61)` with `a(35) = a(61) = 97` and `gcd(1261, 3783) = 1261 = 97 * 13 ≠ 97`.

## Machine-Checked Repair & Stronger Results
Our Lean 4.33.1 Mathlib repair (`lean-bridge/OEIS_A357127_CompleteRepair.lean`) and zero-Mathlib Lean 4.35.0 module (`lean/LTSAudit/A357127Complete.lean`) establish:
1. **Universal Proof of Bouras Conjecture 1 (`conjecture1_universal`):** For ALL `n ≥ 2`, if `a(n) ≠ 1`, then `m = a(n) - n - 1` satisfies `2 ≤ m < a(n)`, `m ≠ n`, and `a(m) = a(n)`.
2. **Exact Sum Identity & GCD Obstruction Formula:** For any twin pair `2 ≤ n < m` with `a(n) = a(m) = p > 1`, necessarily `n + m + 1 = p` and `gcd(n^2 + n + 1, m^2 + m + 1) = p * gcd((n^2 + n + 1) / p, m - n)`.
3. **Minimal Non-Degenerate Conjecture 2 Refutation (`repair_oeis_a357127`):** Restores `(35, 61)` (`a = 97 > 1`, `gcd = 1261 ≠ 97`), plus a cross-checked census of all 206 non-degenerate counterexamples for `n ≤ 5000`.
""",
    "03_erratum_mo217457_golfing_overwrite.md": f"""# Erratum & Non-Degenerate Period-3 Repair: `mo-217457`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Problem ID:** `mo-217457` (`statements/mo-217457.lean`, `proofs/mo-217457.lean`)
- **Attribution / Context:** Credit `@connoranderson` (wiki credit), `@Cameron-Lyons`, `@Genbox`, `@7fff-zip`, `@ricnov`, `@tox5tox5`, PR #28432
- **Audit Taxonomy Class:** `bug` (post-review proof-golfing overwrite to degenerate `(X, 0, 0)` witness)

## Summary
At commit `{COMMIT}`, `proofs/mo-217457.lean` uses a degenerate claim distribution `(X, 0, 0)` where the second and third claims are identically zero (`b(0) = c(0) = 1`), departing from the genuinely joint three-claim insurance recurrence intended in MathOverflow 217457.

## Machine-Checked Non-Degenerate Repair
`lean-bridge/MO217457_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) and `lean/LTSAudit/InsuranceRecurrenceDet.lean` (zero-Mathlib Lean 4.35.0) prove the exact refutation on the strictly non-degenerate symmetric joint PMF `P(0, 0, 0) = 1/4`, `P(1, 1, 1) = 3/4` (`a(0) = b(0) = c(0) = s(0) = 1/4 ∈ (0, 1)`), yielding exact period-3 integer determinant sequences:
- `D_1 = [1, 16, 10, 1, 16, 10, ...]` (`D_1(1) = 16 > 10 = D_1(2)`),
- `D_2 = [-7, -1, -16, -10, ...]` (`D_2(0) = -7 < -1 = D_2(1)`),
simultaneously refuting both monotonicity conjectures infinitely often.
""",
    "04_erratum_mo331165_degenerate_const_density.md": f"""# Erratum & Non-Degenerate Smooth Density Repair: `mo-331165`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Problem ID:** `mo-331165` (`statements/mo-331165.lean`, `proofs/mo-331165.lean`)
- **Attribution / Context:** Credit `@LDJAI`, `@Cameron-Lyons`, `@Genbox`, `@NathanNT`, PR #24394
- **Audit Taxonomy Class:** `gap` (degenerate constant-density witness `∇ρ ≡ 0`)

## Summary
`proofs/mo-331165.lean` refutes the solenoidal Lorentz-current alignment conjecture using constant density `ρ ≡ 1`, which trivially makes `∇ρ ≡ 0` everywhere.

## Machine-Checked Non-Degenerate Repair
`lean-bridge/MO331165_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) and `lean/LTSAudit/SolenoidalCurrentPDE.lean` (zero-Mathlib Lean 4.35.0) supply the smooth, strictly positive, non-constant density and velocity pair `ρ(x, y, z) = exp(x)` and `v(x, y, z) = (0, exp(-x), 0)`, for which `ρ v = (0, 1, 0)` is spatially constant (`div(B × ρv) ≡ 0` for all `B ≠ 0`), while `∇ρ = (exp(x), 0, 0) ≠ 0` and `v ⊥ ∇ρ` everywhere on `ℝ^3`.
""",
    "05_erratum_mo298064_degenerate_1x1_and_infinite_family.md": f"""# Erratum & Infinite Constructive Repair (`p ≡ 3 mod 4`): `mo-298064`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Problem ID:** `mo-298064` (`statements/mo-298064.lean`, `proofs/mo-298064.lean`)
- **Attribution / Context:** Credit `@con123-gif`, `@Cameron-Lyons`, `@25wrt2wrbr-max`, `@justusklocke-cloud`, `@yhay81`, PR #24510
- **Audit Taxonomy Class:** `gap` (degenerate `1 x 1` witness)

## Summary
`proofs/mo-298064.lean` refutes `|S_a(F_q, m, t)| ≤ |S_0(F_q, m, t)|` using the degenerate `1 x 1` case `m = 1, t = 1` where every nonzero `1 x 1` matrix automatically has nonzero trace.

## Machine-Checked Non-Degenerate Repair & Infinite Family
`lean-bridge/MO298064_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) proves the non-degenerate `2 x 2` rank-1 inversion over `ZMod 3` (`|S_0| = 0 < |S_1| = 4`). Moreover, `lean/LTSAudit/SymMatrixTraceRank.lean` (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0) proves the full infinite constructive family: for EVERY prime `p ≡ 3 (mod 4)` and every `a ≠ 0`, `|S_0(F_p, 2, 1)| = 0 < p + 1 = |S_a(F_p, 2, 1)|`, along with exact inversions over `F_2, F_3, F_5`.
""",
    "06_erratum_systemic_prooflen_review_invalidation.md": f"""# Systemic Enhancement: Invalidate or Pin `open_review.json` on Shortest-Proof Replacements

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Affected Files:** `tools/prooflen.py`, `content/open_review.json`, CI review workflow
- **Confirmed Examples:** `mo-107437` (PR #35021), `oeis-a357127` (PR #24312), `mo-217457` (PR #28432), `mo-463783` (PR #33235, `@RiverMint78`, `@Cameron-Lyons`, `@rexmhall09`, `@rodolfoquint`)
- **Audit Taxonomy Class:** `problem` (systemic governance mismatch between golfing automation and human review persistence)

## Root Cause
When a human reviewer audits a proof and records `"confirmed"` in `content/open_review.json`, the JSON entry stores a PR number and prose note describing the mathematical construction, but does not pin the Git blob SHA-256 of the reviewed proof file. Subsequent shortest-proof PRs passing `tools/prooflen.py` (5% and 20 chars shorter) overwrite the proof file without re-queuing review—allowing shorter degenerate witnesses to silently replace reviewed constructions while keeping the `"confirmed"` badge and now-inaccurate review prose.

## Constructive Proposal
1. Record `"proof_sha256"` inside each `content/open_review.json` `"confirmed"` entry.
2. In CI, if a PR modifies a `"confirmed"` proof file, automatically label `needs-re-review` (or prevent auto-merge of shortest-proof replacements on `"confirmed"` entries without reviewer approval).
""",
    "07_erratum_reduction_depth_modus_ponens_farming.md": f"""# Audit Note: Deep Modus-Ponens Reduction Chains (Up to Depth 26 across 23,506 Reductions)

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Affected Surface:** `reductions/` (23,506 files, max depth 26, e.g., `Erdos142` subtree; credit context PR #14031, `@richardsondx` et al.)
- **Audit Taxonomy Class:** `issue` (reduction-depth inflation / leaderboard signal dilution)

## Observation
A full `git ls-tree` census at commit `{COMMIT}` counts 23,506 reduction files with chain depths extending to depth 26. Deep chains frequently wrap an already-open subgoal in trivial modus-ponens or restatement layers, creating many trivial `H2` steps without simplifying the core mathematical obstruction.

## Constructive Proposal
Consider adding a soft depth warning (e.g., depth > 6) or requiring explicit reviewer sign-off for deep nested reductions so genuine structural decompositions (such as the `OpenQuantumProblem35` `R1` reductions) remain prominent.
""",
    "08_erratum_web_api_truncation_and_404_paper_link.md": f"""# Web Bug Report: `/api/solved` 9.47 MB Truncation & Broken `/papers` 404 Link on `lefttosolve.com`

- **Target Surface:** `https://lefttosolve.com` (snapshot 2026-12-06)
- **Affected Endpoints:** `https://lefttosolve.com/api/solved` and `https://lefttosolve.com/papers`
- **Audit Taxonomy Class:** `error` (`/api/solved` invalid truncated JSON) & `hole` (`/papers` 404 link)

## Findings
1. **Truncated JSON on `/api/solved`:** Fetching `https://lefttosolve.com/api/solved` truncates mid-payload at exactly `9,474,048` bytes (likely hitting a serverless/CDN response-size or timeout ceiling), causing `json.loads()` to fail for downstream auditors and tools.
2. **Broken Link on `/papers`:** The public papers page links to `opg-alexas-conjecture-on-primality` (credit `@shc261392`, PR #67053), which returns HTTP 404.

## Constructive Proposal
1. Paginate `/api/solved` (e.g., `?limit=1000&offset=...`) or serve a static pre-compressed `.json.gz` snapshot from CDN/R2.
2. Add a lightweight link-check CI step against `/papers` targets before deploying.
""",
    "09_erratum_wiki_flagged_status_contamination.md": f"""# Wiki Bug Report: `flagged` Problems Surfaced as Solved on `wiki.lefttosolve.com`

- **Target Surface:** `https://wiki.lefttosolve.com` vs. `content/open_review.json` (commit `{COMMIT}`)
- **Audit Taxonomy Class:** `conflict` (cross-site status desynchronization)

## Finding
`content/open_review.json` currently flags `2,167` of `9,835` reviewed entries (22.0%) as `"flagged"` ("the formal statement does not say what the problem says, so the open problem is not solved"). However, on `wiki.lefttosolve.com`, audited flagged entries continue to display as `"solved"` / `"proved"` without surfacing the `"flagged"` status from `open_review.json`.

## Constructive Proposal
Join `content/open_review.json` (`confirmed`, `flagged`, `known`) during the wiki index build so flagged problems clearly render a `flagged (statement defect)` badge and are excluded from solved counts.
""",
    "10_contribution_oqp35_four_unsolved_reduction_steps.md": f"""# Contribution Offer: Machine-Checked Proofs for All 4 Unsolved `OpenQuantumProblem35` `R1.H2` Steps

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `{COMMIT}`)
- **Reduction Targets:**
  - `OpenQuantumProblem35.ame_10_6_open.R1.H2` (reduction PR #140121, credit `@tongenspace`)
  - `OpenQuantumProblem35.ame_11_3_open.R1.H2` (reduction PR #140141, credit `@tongenspace`)
  - `OpenQuantumProblem35.ame_8_6_open.R1.H2` (reduction PR #165619, credit `@webtrading111`)
  - `OpenQuantumProblem35.ame_11_6_open.R1.H2` (reduction PR #167453, credit `@webtrading111`)
- **Audit Taxonomy Class:** Constructive Frontier Contribution

## Summary
At commit `{COMMIT}`, four of the eight `OpenQuantumProblem35.*.R1` reduction trees (`ame_8_4`, `ame_8_10`, `ame_10_10`, `ame_12_10`) already have merged `H2` proofs, while the remaining four (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`) still have open `H2` obligations.

We have independently proved **all four** remaining `H2` steps in Lean 4.33.1 against `FormalConjectures` (zero `sorryAx`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `lean-bridge/OpenQuantumProblem35_ame_10_6_open_R1_H2.lean` — Even-cut complement symmetry (`A * Aᴴ = c • 1 -> Aᴴ * A = c • 1`) + automatic trace normalization + permutation invariance.
2. `lean-bridge/OpenQuantumProblem35_ame_11_3_open_R1_H2.lean` — General Frobenius-distance Scott purity identity `∑ ‖ρ - I/d^m‖^2 = Tr(ρ^2) - d^{{-m}}` and equality characterization.
3. `lean-bridge/OpenQuantumProblem35_ame_8_6_and_11_6_open_R1_H2.lean` — Discrete Heisenberg–Weyl character orthogonality and Fourier inversion over `(Fin m -> Fin d)` (discharging both `ame_8_6_open.R1.H2` and `ame_11_6_open.R1.H2`).

*(Scope note: these PRs discharge the four open structural `H2` reduction steps; the parent open AME existence conjectures remain open at their `H1` leaves.)*
""",
}


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    for name, body in ISSUES.items():
        (OUT / name).write_text(body.strip() + "\n", encoding="utf-8")
    print(f"Wrote {len(ISSUES)} GitHub issue drafts to {OUT}")


if __name__ == "__main__":
    main()
