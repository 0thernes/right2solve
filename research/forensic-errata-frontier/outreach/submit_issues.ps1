# SPDX-License-Identifier: Apache-2.0
# Safe, human-gated non-PR GitHub review-report dispatcher for non-security errata (02..10).
# Conforms strictly to lefttosolve2/open-math-agents/.github/ISSUE_TEMPLATE/review-report.yml.
# IMPORTANT:
#   1. Zero Pull Requests are created; every submission uses the official review-report Issue channel.
#   2. Dossier 01 (V1/V3 verifier security patch) is intentionally EXCLUDED from automated
#      public issue posting; disclose privately to maintainer first via GitHub Security Advisory
#      or direct email!
#   3. Defaults to -DryRun so nothing is submitted until you pass -Execute after running
#      `gh auth login -h github.com`.

param(
    [string]$Repo = "lefttosolve2/open-math-agents",
    [switch]$Execute
)

$ErrorActionPreference = "Stop"
$OutreachDir = Split-Path -Parent $MyInvocation.MyCommand.Path

$Issues = @(
    @{ Title = "Review: mo-107437 — prooflen.py silent overwrite loophole (also mo-217457, mo-463783)"; File = "02_erratum_prooflen_overwrites_mo107437_mo217457_mo463783.md" },
    @{ Title = "Review: mo-298064 — 1x1 degeneracy loophole vs universal prime-field m=2 classification"; File = "03_erratum_mo298064_finite_field_universal.md" },
    @{ Title = "Review: mo-331165 — constant-density rho=1 loophole vs decaying physical counterexample"; File = "04_erratum_mo331165_solenoidal_pde_decaying.md" },
    @{ Title = "Review: oeis-a221902.R1 — 9-problem euler_mersenne mod-3 vacuous reduction ring + Euler 1747 split"; File = "05_erratum_wiki_euler_mersenne_mod3_ring_and_euler1747.md" },
    @{ Title = "Review: mo-137989 — universal all-prime mod-p^2 supercongruence and mod-p^3 Franel-4 law W4(p)"; File = "06_erratum_mo137989_apery_franel4_obstruction.md" },
    @{ Title = "Review: arxiv-2603.18243 — fixed survey depth N=10000 vs asymptotic scaling order"; File = "07_erratum_arxiv_2603_18243_fixed_cutoff_drift.md" },
    @{ Title = "Review: mo-427161 — already-answered MO/MSE metadata drift (also mo-260379)"; File = "08_audit_already_answered_mo_mse_confirmed.md" },
    @{ Title = "Review: oeis-a357127 — fallback-branch loophole on bundled conjectures + universal Lean 4 resolution"; File = "09_review_report_oeis_a357127_bouras.md" },
    @{ Title = "Review: arxiv-2610.17046 — prior-work collision (Zenodo DOI 10.5281/zenodo.24618574) & Dec 7 ledger audit"; File = "10_review_report_2026_12_07_live_census_and_prior_work.md" },
    @{ Title = "Review: oeis-a298076 — negative-base natAbs sign-flip loophole vs universal positive-base resolution"; File = "11_review_report_oeis_a298076_ordowski.md" },
    @{ Title = "Review: wpc-hilbert-twelfth-problem — unconstrained phantom-Prop structure tautology (162 pts)"; File = "12_review_report_wpc_hilbert_twelfth_problem.md" },
    @{ Title = "Review: wpc-final-state-conjecture — unconstrained PhysicalModel Unit/True/False interface collapse (144 pts)"; File = "13_review_report_wpc_final_state_conjecture.md" },
    @{ Title = "Review: wp-first-order-theories — missing positivity guard allowing card=0 collapse (96 pts)"; File = "14_review_report_wp_first_order_theories.md" },
    @{ Title = "Review: wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true — missing 1<=n guard allowing n=0 collapse (96 pts)"; File = "15_review_report_wp_differential_poincare_dim0.md" }
)

if ($Execute) {
    & gh auth status 2>&1 | Out-Null
    if ($LASTEXITCODE -ne 0) {
        throw "gh CLI is not authenticated. Run 'gh auth login -h github.com' first, then re-run with -Execute."
    }
}

foreach ($item in $Issues) {
    $bodyPath = Join-Path $OutreachDir $item.File
    if (-not (Test-Path -LiteralPath $bodyPath)) {
        throw "Missing dossier file: $bodyPath"
    }
    if ($Execute) {
        Write-Host "Creating review-report issue on ${Repo}: $($item.Title)"
        & gh issue create --repo $Repo --label "review-report" --title $item.Title --body-file $bodyPath
    } else {
        Write-Host "[DRY-RUN] Would create review-report issue on ${Repo}: $($item.Title) (body: $($item.File))"
    }
}

if (-not $Execute) {
    Write-Host ""
    Write-Host "Dry-run complete (14 non-security review-report issues validated; Dossier 01 held for private disclosure)."
    Write-Host "After privately disclosing 01_lts_maintainer_verifier_security_patch.md and authenticating with 'gh auth login -h github.com', re-run with -Execute."
}
