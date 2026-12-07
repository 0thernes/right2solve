# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
<#
.SYNOPSIS
  Dry-run-first helper to file the 7 constructive public errata reports against lefttosolve2/open-math-agents.
  NEVER files the embargoed tools/lint.py security advisory (submit privately via GitHub Security tab per SECURITY.md).
.EXAMPLE
  pwsh -NoProfile -File outreach/file_public_issues.ps1            # Dry-run preview
  pwsh -NoProfile -File outreach/file_public_issues.ps1 -Execute   # File issues after `gh auth login`
#>
param(
  [switch]$Execute,
  [string]$Repo = "lefttosolve2/open-math-agents"
)
$ErrorActionPreference = "Stop"
$Reports = @(
  @{ Title = "Review: mo-107437 — golf overwrite replaced reviewed C_4 refutation with degenerate n=1 zero matrix"; File = "outreach/errata_reports/01_mo_107437_review_report.md"; Label = "review-report" },
  @{ Title = "Review: mo-217457 — golf overwrite replaced ~1,000-line proof with degenerate X_2=X_3=0 witness"; File = "outreach/errata_reports/02_mo_217457_review_report.md"; Label = "review-report" },
  @{ Title = "Review: mo-298064 — degenerate 1x1 witness (m=t=1, F_2) left confirmed; non-degenerate odd-q law provided"; File = "outreach/errata_reports/03_mo_298064_review_report.md"; Label = "review-report" },
  @{ Title = "Review: mo-331165 — degenerate constant rho=1 witness left confirmed; smooth orthogonal family provided"; File = "outreach/errata_reports/04_mo_331165_review_report.md"; Label = "review-report" },
  @{ Title = "Review: mo-237999 — statement omits Question (b) and proof uses reducible zero-row sink matrix"; File = "outreach/errata_reports/05_mo_237999_review_report.md"; Label = "review-report" },
  @{ Title = "Review: opg-alexas-conjecture-on-primality — confirmed entry missing proofs/ file on main (HTTP 404)"; File = "outreach/errata_reports/06_opg_alexas_missing_proof.md"; Label = "review-report" },
  @{ Title = "Bug: tools/prooflen.py delimited-identifier length spoofing & tools/lint.py:600 eval exponentiation DoS"; File = "outreach/errata_reports/07_checker_prooflen_and_lint_dos.md"; Label = "bug" }
)

foreach ($r in $Reports) {
  if (-not (Test-Path -LiteralPath $r.File)) { throw "Missing report file: $($r.File)" }
  if ($Execute) {
    Write-Host "Filing: $($r.Title)" -ForegroundColor Cyan
    gh issue create -R $Repo --title $r.Title --body-file $r.File --label $r.Label
  } else {
    Write-Host "[DRY-RUN] gh issue create -R $Repo --title `"$($r.Title)`" --body-file `"$($r.File)`" --label `"$($r.Label)`""
  }
}
if (-not $Execute) {
  Write-Host "`nDry-run complete. Authenticate with 'gh auth login' and re-run with -Execute after manual review." -ForegroundColor Yellow
}
