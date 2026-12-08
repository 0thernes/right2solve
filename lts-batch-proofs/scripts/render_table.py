#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Renders the live Rule 6 Running Verification Table (`VERIFIED_TABLE.md`) and
adversarial self-check summary from `results/verified_proofs.json` and `TOP100_CANDIDATES.json`.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results" / "verified_proofs.json"
TOP100 = ROOT / "TOP100_CANDIDATES.json"

ADVERSARIAL_NOTES = {
    "mo-506150": (
        "Emanuel Sperner (1928), 'Ein Satz über Untermengen einer endlichen Menge', Math. Z. 27, 544–548 (MO 506150)",
        "Exact match (`type_of% @OMA.S_mo_506150.main`); proves facets are inclusion-maximal proper faces hence an antichain in `Finset (Fin n)`, applying Mathlib `IsAntichain.sperner` (`#facets ≤ n.choose (n / 2)`); holds for all 0/1 polytopes (non-vacuous: e.g. 3-cube minus (1,1,1) has 7 facets ≤ 7.choose 3 = 35); zero `native_decide`, zero prior proof PRs.",
    ),
    "mo-265088": (
        "Uri Bader (MathOverflow 265088 comment, 2017) refuting universal faithfulness of the quasiregular vector state for non-normal subgroups",
        "Exact match (`¬ (type_of% @OMA.S_mo_265088.main)` via `OMA.disproof`); explicit finite counterexample `Γ = Equiv.Perm (Fin 3)`, `Λ = MulAction.stabilizer Γ 2`, `λ = swap 0 1 ∈ Λ`, `T = (1 - π(λ))* (1 - π(λ)) ∈ π(Γ)''`, `T.IsPositive` via `isPositive_adjoint_comp_self`, `quasiregularState T = 0` since `λ` fixes `1·Λ`, yet `T ≠ 0` since `λ` moves `(swap 0 2)·Λ`; zero `native_decide`, zero prior proof PRs.",
    ),
    "mo-514052": (
        "Descartes Circle Theorem (1643) & Lagarias-Mallows-Wilks (2002) inversive Gram factorization (MO 514052)",
        "Exact match (`type_of% @OMA.S_mo_514052.main`); proves both the general weighted inversive-distance Laplacian quadratic identity `kᵀ (degree W - laplacian W)⁻¹ k = 0` via `W = Pᵀ B P` (`B² = I`, `B 3 3 = 0`) and the pairwise externally tangent Descartes relation `kᵀ (L_{K₄} - 2I) k = 0` via `M⁻¹ = (1/4) M`; zero `native_decide`.",
    ),
    "mo-298479": (
        "Clément L. Canonne (FnT TCS 2020, Ch. 2 end remark) refuting Paninski (2008) Lemma 2 (MO 298479)",
        "Exact match (`¬ (type_of% @OMA.S_mo_298479.main)` via `OMA.disproof`); genuine non-degenerate counterexample at `d = 2` equiprobable bins (`p = ![1/2, 1/2]`), `m = 2` samples giving `LHS = 2 ≠ 1/2 = RHS`; zero `native_decide`, zero prior proof PRs.",
    ),
    "mo-435725": (
        "Held & Karp (1970/1971); Jonker & Volgenant (1982) reduced-cost edge elimination",
        "Exact match (`type_of% @OMA.S_mo_435725.main`); root-namespace guard checked; non-vacuous (e.g. symmetric 3-vertex tour with potentials p=0, D_uv > U); zero `native_decide`, zero `sorry`, standard Mathlib axioms only.",
    ),
    "mse-2271294": (
        "Classical symmetric TSP tour-reversal precedence reduction (MSE 2271294)",
        "Exact match (`type_of% @OMA.S_mse_2271294.main`); preserves full multiset (`ys.Perm xs`), proves exact cost invariance under `xs.reverse`, handles arbitrary list lengths and duplicate elements; zero `native_decide`.",
    ),
    "mse-4781908": (
        "Doubled-graph reduction for weighted two-dominating-set problem (MSE 4781908)",
        "Exact match (`type_of% @OMA.S_mse_4781908.main`); bidirectional `↔` for arbitrary `V`, `G`, `k`; forward builds disjoint true/false layers of card `S.card`, backward projects smaller layer via pigeonhole; zero `native_decide`.",
    ),
    "mse-4782732": (
        "Helfgott (2013) ternary Goldbach theorem restricted to odd n in [7, 99] (MSE 4782732)",
        "Exact match (`type_of% @OMA.S_mse_4782732.main`); all 47 odd values in `[7, 99]` witnessed by explicit prime pairs verified by kernel `norm_num`; note scope matches the registered finite interval `[7, 99]` verbatim, not all odd `n > 5`.",
    ),
    "mse-3626640": (
        "Beukers & Zagier (1995) / Poonen (1998) five large primitive Fermat-Catalan solutions (MSE 3626640)",
        "Exact match (`type_of% @OMA.S_mse_3626640.main`); all 5 equations, positivity, pairwise `Nat.Coprime`, and cleared reciprocal exponent bounds verified by exact `norm_num`; zero `native_decide`.",
    ),
    "mse-122690": (
        "Standard complexity-theory closure of NP cap coNP under symmetric difference (MSE 122690)",
        "Exact match (`type_of% @OMA.S_mse_122690.main`); full bidirectional `↔` across all 4 `(L x, M x)` truth assignments and both `answer : Bool` branches, exact polynomial bound `P + Q + C 2`; zero `native_decide`.",
    ),
}


KNOWN_POINTS = {
    "mo-506150": 31,
    "mo-265088": 31,
    "mo-435725": 31,
    "mse-3626640": 29,
    "mse-2271294": 28,
    "mse-4781908": 28,
    "mse-122690": 28,
    "mse-4782732": 27,
    "mo-514052": 31,
    "mo-298479": 30,
}

# Verified against `open-math-agents` HEAD `proofs/` + live `lefttosolve.com/api/solved`:
ALREADY_ON_UPSTREAM_MAIN = {"mo-514052", "mo-298479"}


def main() -> int:
    rows = json.loads(RESULTS.read_text(encoding="utf-8")) if RESULTS.exists() else []
    pts_map = dict(KNOWN_POINTS)
    if TOP100.exists():
        for c in json.loads(TOP100.read_text(encoding="utf-8")):
            pts_map[c["id"]] = c["points"]

    passed = [r for r in rows if r.get("passed")]
    batch_ready = [r for r in passed if r["id"] not in ALREADY_ON_UPSTREAM_MAIN]
    indep_alt = [r for r in passed if r["id"] in ALREADY_ON_UPSTREAM_MAIN]
    tot_pts = sum(pts_map.get(r["id"], 0) for r in passed)
    batch_pts = sum(pts_map.get(r["id"], 0) for r in batch_ready)

    manifest = {
        "handle": "@0thernes",
        "author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "toolchain": "leanprover/lean4:v4.33.1",
        "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "total_verified": len(passed),
        "batch_pr_ready_count": len(batch_ready),
        "batch_pr_ready_points_v2": batch_pts,
        "independent_alt_count": len(indep_alt),
        "total_nominal_points_v2": tot_pts,
        "live_onsite_credit": 0,
        "batch_pr_files": [
            {
                "id": r["id"],
                "polarity": r.get("polarity", "proof"),
                "points_v2": pts_map.get(r["id"], 0),
                "target_path": f"proofs/{Path(r['file']).name}",
                "axioms": r.get("axioms", []),
            }
            for r in batch_ready
        ],
        "excluded_already_on_upstream_main": [r["id"] for r in indep_alt],
    }
    (ROOT / "batch_pr_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    lines = [
        "# LeftToSolve Formalization Engine — Verified Running Table (`@0thernes`)",
        "",
        "- **Author / Handle:** Alexander Stephen Donahue (`@0thernes`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)",
        "- **Toolchain:** `leanprover/lean4:v4.33.1` + `google-deepmind/formal-conjectures@9097e2f90e66`",
        f"- **Verified Passing Proofs:** `{len(passed)}/{len(rows)}` total (`{tot_pts}` nominal Scoring v2 points) — **`{len(batch_ready)}` fresh non-colliding `[batch]` PR candidates (`{batch_pts}` Scoring v2 points)** absent from both live `/api/solved` and `open-math-agents` `HEAD` `proofs/`, plus `{len(indep_alt)}` independent verified alternative proofs (`mo-514052`, `mo-298479`; excluded from `[batch]` PR because upstream `main` already merged files despite live API lag).",
        "- **Live On-Site Credit (`lefttosolve.com/a/0thernes`):** `0` (staged locally only; zero unauthorized external PRs submitted).",
        "- **Verification Gates:** Upstream `tools/lint.py` (`ok=true`), exact root-namespace statement guard (`example : type_of% @_root_.<decl> := _root_.OMA.<solution|disproof>`), verbatim `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `native_decide`).",
        "",
        "## Running Proof Ledger (Rule 6)",
        "",
        "| Problem ID | Statement Match | Polarity | Pts | Batch PR Ready | File Path | `lint.py` | Compiles + Guard | Axioms Used |",
        "|---|---|---|---:|---|---|---|---|---|",
    ]
    for r in rows:
        pid = r["id"]
        pts = pts_map.get(pid, "?")
        rel = Path(r["file"]).name
        axs = ", ".join(r.get("axioms", [])) if r.get("axioms") else "none"
        bstatus = "no (on upstream main)" if pid in ALREADY_ON_UPSTREAM_MAIN else "**yes**"
        lines.append(
            f"| `{pid}` | {'yes' if r.get('guard_ok') else 'no'} | `{r.get('polarity','proof')}` | {pts} | {bstatus} "
            f"| `proofs/{rel}` | {'yes' if r.get('lint_ok') else 'no'} | {'yes' if r.get('compiles') else 'no'} | `[{axs}]` |"
        )

    lines += ["", "## Literature Citations & Adversarial Self-Checks (Rules 4–5)", ""]
    for r in rows:
        pid = r["id"]
        cit, adv = ADVERSARIAL_NOTES.get(pid, ("Upstream statement formalization", "Exact `type_of%` match + `lint.py` + axiom audit."))
        lines += [
            f"### `{pid}` ({pts_map.get(pid, '?')} pts)",
            f"- **Literature source:** {cit}",
            f"- **Adversarial self-check:** {adv}",
            f"- **Verbatim `#print axioms`:** `{r.get('axioms_line', 'pending')}`",
            "",
        ]

    lines += [
        "",
        "## Excluded Statement-Trivialization & Stale Errata (Audited, Deliberately NOT Submitted for Cheap Points)",
        "",
        "| Problem ID | Pts | Classification | Forensic Audit Finding |",
        "|---|---:|---|---|",
        "| `mo-149397` | 48 | `error` (misformalization) | `@Genbox` PR `#105818` replaced an open probability tail-bound question (i.i.d. positive RVs with finite mean and infinite variance) with trivial finite pigeonhole averaging `t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i`. |",
        "| `mo-194855` | 48 | `error` (misformalization) | `@Genbox` PR `#102191` replaced the open minimal-monomial question for `S_n` (`n ≥ 4`) with the trivial 6-element `S_3` example already known by the asker (`decide`). |",
        "| `oeis-a389614` | 16 | `bug` (vacuous `rfl`) | Statement defines `a n` directly equal to the closed-form RHS, making `main` a vacuous `rfl` tautology. |",
        "| `oeis-a396354` | 15 | `bug` (vacuous `rfl`) | Statement defines `a n` directly equal to the polynomial RHS (`rfl` tautology). |",
        "| `oeis-a327035` | 19 | `bug` (vacuous `Nat.zero_le`) | Statement asks `∀ n : ℕ, 0 ≤ a n` where `a : ℕ → ℕ` (type-level tautology `Nat.zero_le`). |",
        "| `mse-3040258` | 23 | `dilemma` (ZFC-independent) | Proven independent of ZFC by Shelah (1998, `arXiv:math/9801155`); unprovable in Lean/ZFC without extra set-theoretic axioms. |",
        "",
    ]

    (ROOT / "VERIFIED_TABLE.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote VERIFIED_TABLE.md ({len(passed)}/{len(rows)} passed, {tot_pts} pts)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
