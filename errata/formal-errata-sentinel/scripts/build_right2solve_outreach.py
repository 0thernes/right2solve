#!/usr/bin/env python3
"""Generate exact tools/review_vote.py-compliant, non-duplicate VERIFY.md Review Reports,
one-click GitHub Issue / Private Security Advisory links, and submission manifest for 0thernes."""
from __future__ import annotations

import hashlib
import json
import pathlib
import urllib.parse

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "outreach"
RV_DIR = OUT / "review_reports_non_duplicate"
RV_DIR.mkdir(parents=True, exist_ok=True)

REPO_URL = "https://github.com/0thernes/right2solve"
UPSTREAM_REPO = "lefttosolve2/open-math-agents"

# Exact dropdown strings from lefttosolve2/open-math-agents/.github/ISSUE_TEMPLATE/review-report.yml
KIND_LOOPHOLE = "An accepted proof only exploits a loophole"
KIND_MISSTATED = "The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)"
KIND_SETTLED = "The problem was already settled elsewhere (paper, OEIS, MathOverflow, earlier proof)"

NON_DUPLICATE_REPORTS = [
    {
        "id": "ERR-03",
        "problem": "mo-107437",
        "pr": "#35021",
        "kind": KIND_LOOPHOLE,
        "title": "Review: mo-107437 — confirmed C_4 counterexample silently overwritten on main by degenerate 1x1 zero matrix",
        "details": (
            "1. **Post-review proof degradation (`tools/prooflen.py` overwrite):** "
            "`content/open_review.json` marks `mo-107437` as `confirmed` (PR #35021) citing a directed 4-cycle counterexample (`λ = ±i`), "
            "yet `proofs/mo-107437.lean` on `main` (433 B, 5 code lines at pinned commit `bbb65165`) proves the negation solely via the degenerate `1×1` zero matrix (`n = 1`, `A = !![0]`).\n\n"
            "2. **Non-degenerate machine-checked resolution (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):** "
            f"Full proofs and exact zero-float verification are archived in {REPO_URL} (`errata-sentinel/lean/FormalErrataSentinel/DigraphBlockLaplacian.lean`): "
            "(a) restored exact `C_4` Gaussian-integer eigenpair `M(C_4)v = +iv` (`c4_exact_imaginary_eigenpair`); "
            "(b) exact Hurwitz sign law `N_LHP(C_k) = 2 * ((k - 1) / 4)` with sharp threshold `k = 5` (`cycle_unstable_count_formula`); "
            "(c) purely integer `C_6` open-LHP proof via `P_6(λ) = λ^4 - 3λ^3 + 2λ^2 + 1` (`c6_quartic_forces_negative_real_part`); "
            "(d) machine-checked exact block-similarity transpose isospectrality `S M(A^T) S⁻¹ = Σ (S M(A) S⁻¹)^T Σ` (`transpose_block_similarity_identity`); "
            "(e) exhaustive exact Cauchy–Sturm census across all `1,048,576` 5-vertex digraphs (`264` open-LHP, unique girth-3 stabilization on `C_5+(0→3)`), plus certified re-entrant Hopf destabilization on `C_{4r}+ε(0→4m)`.\n\n"
            "3. **Recommended action:** Flag the degenerate `1×1` proof on `main`, restore a genuine `n ≥ 4` proof (`C_4` / `C_6`), and prevent `tools/prooflen.py` from overwriting already-`confirmed` proofs without triggering re-review."
        ),
    },
    {
        "id": "ERR-04",
        "problem": "mo-217457",
        "pr": "#28432",
        "kind": KIND_LOOPHOLE,
        "title": "Review: mo-217457 — confirmed ~1,000-line proof silently overwritten on main by degenerate (X,0,0) stub",
        "details": (
            "1. **Post-review proof degradation (`tools/prooflen.py` overwrite):** "
            "`content/open_review.json` marks `mo-217457` as `confirmed` (PR #28432) referencing a substantial random-walk proof, "
            "yet `proofs/mo-217457.lean` on `main` (824 B, 11 code lines at commit `bbb65165`) uses a degenerate `(X, 0, 0)` stub with two identically zero claims.\n\n"
            "2. **Non-degenerate machine-checked resolution (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):** "
            f"In {REPO_URL} (`errata-sentinel/lean/FormalErrataSentinel/NonDegenerateErrataResolvers.lean`, `mo217457_nondegenerate_strict_refutation`), "
            "we machine-check the strictly non-degenerate symmetric joint law `P(0,0,0) = 1/4, P(1,1,1) = 3/4` (all three marginals `Bernoulli(3/4)`), "
            "producing exact period-3 integer determinants `D_1(0..4) = [1, 16, 10, 1, 16]` and `D_2(0..4) = [-7, -1, -16, -10, -1]`, strictly violating both monotonicities.\n\n"
            "3. **Recommended action:** Flag the degenerate `(X, 0, 0)` file on `main`, require non-degenerate marginals in the statement or restore the reviewed proof, and lock `confirmed` files against automated `prooflen.py` overwrites."
        ),
    },
    {
        "id": "ERR-05",
        "problem": "mo-298064",
        "pr": "#24510",
        "kind": KIND_LOOPHOLE,
        "title": "Review: mo-298064 — confirmed disproof checks only degenerate 1x1 matrix [1] over F_2",
        "details": (
            "1. **Degenerate 1×1 loophole:** "
            "`proofs/mo-298064.lean` (686 B, `confirmed` via PR #24510) refutes the statement solely at `m = 1, t = 1` over `F_2` (`|S_0(1,1,F_2)| = 0 < 1 = |S_1(1,1,F_2)|`), bypassing genuine `m ≥ 2` symmetric matrices.\n\n"
            "2. **Universal non-degenerate machine-checked resolution (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):** "
            f"In {REPO_URL} (`errata-sentinel/lean/FormalErrataSentinel/FiniteFieldTraceRank.lean`): "
            "(a) universal conservation obstruction `mo298064_universal_every_prime_fails` proving `(S_0(2,1)+S_0(2,2)) + 1 = S_a(2,1)+S_a(2,2)` so EVERY `p ≥ 2` and EVERY `0 < a < p` strictly fails at `t = 1` or `t = 2`; "
            "(b) constructive First Supplement to Quadratic Reciprocity via free `C_4`-orbits (`no_sqrt_neg_one_of_prime_mod4_3`) yielding `|S_0(2,1,F_p)| = 0 < 2 ≤ |S_a(2,1,F_p)|` for ALL primes `p ≡ 3 (mod 4)` (`mo298064_all_primes_3_mod_4`); "
            "(c) exact `3×3` trace-rank counts for `p ∈ {2, 3}` in Lean 4 (`mo298064_m3_exact_p2_p3`) and `p ∈ {2, 3, 5, 7}` in exact native oracles (`Δ_1 = -1`, `Δ_2 = -p^2`, `Δ_3 = +p^2` for odd `p`, flipped at `p = 2`).\n\n"
            "3. **Recommended action:** Flag the degenerate `m = 1` witness and require `m ≥ 2` in `statements/mo-298064.lean`."
        ),
    },
    {
        "id": "ERR-06",
        "problem": "mo-331165",
        "pr": "#24394",
        "kind": KIND_LOOPHOLE,
        "title": "Review: mo-331165 — confirmed disproof uses constant density ρ ≡ 1 (∇ρ ≡ 0) bypassing non-collinearity",
        "details": (
            "1. **Degenerate constant-density loophole:** "
            "`proofs/mo-331165.lean` (339 B, `confirmed` via PR #24394) disproves the claim using constant `ρ ≡ 1` (hence `∇ρ ≡ 0`) and constant `v ≡ e_0`, bypassing the physical non-collinearity question.\n\n"
            "2. **Non-degenerate machine-checked resolution (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):** "
            f"In {REPO_URL} (`errata-sentinel/lean/FormalErrataSentinel/NonDegenerateErrataResolvers.lean`, `mo331165_nonconstant_orthogonal_refutation`), "
            "we verify the smooth, strictly positive, non-constant witness `ρ(x,y,z) = 1 + x^2 > 0`, `v(x,y,z) = (0, (1+x^2)⁻¹, 0)`, "
            "for which `ρ (B × v) = (-B_z, 0, B_x)` is constant (`div = 0` identically for every `B`), `∇ρ = (2x, 0, 0) ≠ 0` whenever `x ≠ 0`, and `v · ∇ρ = 0` everywhere (strict orthogonality).\n\n"
            "3. **Recommended action:** Flag the trivial constant-`ρ` loophole and add a non-constant density hypothesis (`∃ x, ∇ρ(x) ≠ 0`) to `statements/mo-331165.lean`."
        ),
    },
    {
        "id": "ERR-11",
        "problem": "aist-optimal-komlos-constant",
        "pr": "#164374",
        "kind": KIND_SETTLED,
        "title": "Review: aist-optimal-komlos-constant — PR #164374 proves only previously published bounds (same pattern as #100123)",
        "details": (
            "1. **Already-known literature bounds:** "
            "Pending PR #164374 proves only the already-published bounds `1 + sqrt(2) ≤ K* < 6.9013` without determining `K*` or sharpening published bounds — "
            "repeating the exact open-ended bound loophole previously flagged on `aist-difference-bases-constant` (issue #100123).\n\n"
            f"2. **Evidence & audit record:** Archived in {REPO_URL} (`errata-sentinel/data/errata_catalog.json`, dossier `ERR-11`).\n\n"
            "3. **Recommended action:** Reclassify as `known` / `flagged` consistent with #100123 and tighten the formal statement to require sharpening the published interval."
        ),
    },
]

EXISTING_OPEN_ISSUES_CONFIRM_NOTES = [
    ("ERR-07", "wpc-hilbert-twelfth-problem", "#197480 / #171960", "hilbert12_stub_unconditionally_true (0 axioms [])"),
    ("ERR-08", "wpc-final-state-conjecture", "#204345", "final_state_stub_unconditionally_false (0 axioms [])"),
    ("ERR-09", "wp-bost-conjecture", "#204086", "bost_functor_stub_unconditionally_false (0 axioms [])"),
    ("ERR-10a", "wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron", "#198835", "holyhedron_precedence_bug_all_n ([propext, Quot.sound])"),
    ("ERR-10b", "wp-manin-conjecture", "#194884", "manin_dimension_guard ([propext, Quot.sound])"),
]


def format_review_vote_body(rep: dict) -> str:
    """Exact GitHub Issue Form rendering parsed by lefttosolve2/open-math-agents/tools/review_vote.py."""
    return (
        f"### Problem or step id\n\n{rep['problem']}\n\n"
        f"### Finding\n\n{rep['kind']}\n\n"
        f"### Pull request concerned (if any)\n\n{rep['pr']}\n\n"
        f"### Evidence\n\n{rep['details']}\n\n"
        f"### Independence\n\n- [X] This report is not about my own proof (reviews of your own work are not counted).\n"
    )


def prefilled_issue_url(rep: dict) -> str:
    params = urllib.parse.urlencode({
        "template": "review-report.yml",
        "title": rep["title"],
        "problem": rep["problem"],
        "kind": rep["kind"],
        "pr": rep["pr"],
        "details": rep["details"],
    })
    return f"https://github.com/{UPSTREAM_REPO}/issues/new?{params}"


def main() -> None:
    manifest_reports = []
    hub_lines = [
        "# Right2Solve (`0thernes`) — Verified Non-PR LTS Submission Hub",
        "",
        "- **GitHub / LTS Auditor Handle:** `0thernes` (profile & Auditor track credits on `https://lefttosolve.com/contributors#auditors` are bound directly to GitHub handle `0thernes`; `https://lefttosolve.com/login` and `/account` return `HTTP 404` as of `2026-12-07T12:26Z` because OAuth login is disabled by site operators).",
        "- **Legal Author (Papers & Proofs):** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).",
        f"- **Canonical Public Repository:** `{REPO_URL}`",
        "- **Policy Compliance:** Zero PRs, zero live exploitation, zero duplicate issues, strictly compliant with upstream `SECURITY.md` and `VERIFY.md` §3 (`tools/review_vote.py`).",
        "",
        "## 1. Private Vulnerability Disclosure (`SECURITY.md` — DO NOT POST PUBLICLY!)",
        "",
        "- **Status on live upstream `main` (`4627329e`, `2026-12-07T12:15:49Z`):** **STILL UNPATCHED** (`tools/lint.py#L184-L225` still omits `'c'` Char literals).",
        f"- **Official Private Channel:** [Report a vulnerability on `lefttosolve2/open-math-agents`](https://github.com/{UPSTREAM_REPO}/security/advisories/new)",
        "- **Advisory & Live-Tested Patch:** `outreach/PRIVATE_CVD_SECURITY_ADVISORY.md` + `outreach/PATCH_lint_py_and_check_sh.diff`.",
        "",
        "## 2. Non-Duplicate Official Review Reports (`VERIFY.md` §3 — Parsed by `tools/review_vote.py`)",
        "",
        "| ID | Problem | Existing LTS Issues (`2026-12-07`) | Exact Markdown Body | One-Click Submit (`0thernes`) |",
        "|---|---|---|---|---|",
    ]

    for rep in NON_DUPLICATE_REPORTS:
        body = format_review_vote_body(rep)
        md_path = RV_DIR / f"{rep['id']}_{rep['problem']}.md"
        md_path.write_text(f"# {rep['title']}\n\n{body}", encoding="utf-8")
        url = prefilled_issue_url(rep)
        sha = hashlib.sha256(md_path.read_bytes()).hexdigest()
        manifest_reports.append({
            "id": rep["id"],
            "problem": rep["problem"],
            "pr": rep["pr"],
            "kind": rep["kind"],
            "title": rep["title"],
            "file": str(md_path.relative_to(ROOT)).replace("\\", "/"),
            "sha256": sha,
            "prefilled_github_issue_url": url,
            "duplicate_check_2026_12_07": "0_open_issues_for_this_defect",
        })
        hub_lines.append(
            f"| `{rep['id']}` | `{rep['problem']}` | None for this defect | `{md_path.name}` | [Open Pre-Filled Issue]({url}) |"
        )

    hub_lines.extend([
        "",
        "## 3. Already-Open LTS Issues (Zero Duplicates — Optional Supporting Evidence Comments)",
        "",
        "Live search on `2026-12-07T12:25Z` confirmed these 5 Wikipedia targets already have open issues; do **not** open duplicates. Optionally link our zero-axiom `[]` Lean 4.35.0 proofs as supporting comments:",
        "",
        "| ID | Problem | Existing Open Issue | Zero-Axiom Lean 4.35.0 Witness (`0thernes/right2solve`) |",
        "|---|---|---|---|",
    ])
    for eid, prob, iss, thm in EXISTING_OPEN_ISSUES_CONFIRM_NOTES:
        hub_lines.append(f"| `{eid}` | `{prob}` | `{iss}` | `{thm}` |")

    hub_lines.extend([
        "",
        "## 4. Automated Authenticated Submission CLI (`--dry-run` default)",
        "",
        "To submit the 5 non-duplicate `VERIFY.md` Review Reports programmatically from your authenticated `0thernes` token (strictly excluding `ERR-01`/`ERR-02` per `SECURITY.md`, checking live GitHub for duplicates first):",
        "",
        "```bash",
        "# Dry-run preview (default — zero network writes):",
        "python scripts/submit_verified_reports.py",
        "",
        "# Execute with your own authenticated 0thernes GitHub PAT (public_repo scope):",
        "GITHUB_TOKEN=ghp_... python scripts/submit_verified_reports.py --execute",
        "```",
    ])

    hub_path = OUT / "RIGHT2SOLVE_SUBMISSION_HUB.md"
    hub_path.write_text("\n".join(hub_lines) + "\n", encoding="utf-8")

    man_path = OUT / "RIGHT2SOLVE_SUBMISSION_MANIFEST.json"
    man_path.write_text(json.dumps({
        "auditor_handle": "0thernes",
        "legal_author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "canonical_repo": REPO_URL,
        "upstream_target": UPSTREAM_REPO,
        "verified_live_utc": "2026-12-07T12:26:00Z",
        "upstream_head_lint_still_unpatched": "4627329e",
        "lefttosolve_login_status": "HTTP 404 (OAuth login disabled by site operators; profiles tied to GitHub handle 0thernes)",
        "private_cvd_url": f"https://github.com/{UPSTREAM_REPO}/security/advisories/new",
        "non_duplicate_review_reports": manifest_reports,
        "existing_open_issues_deduplicated": [
            {"id": a, "problem": b, "existing_issue": c, "lean_witness": d}
            for a, b, c, d in EXISTING_OPEN_ISSUES_CONFIRM_NOTES
        ],
    }, indent=2), encoding="utf-8")
    print(f"Generated {hub_path} and {man_path} ({len(manifest_reports)} non-duplicate reports + CVD link)!")


if __name__ == "__main__":
    main()
