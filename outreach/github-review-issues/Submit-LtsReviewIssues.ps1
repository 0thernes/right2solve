<#
.SYNOPSIS
  Submit the three verified, evidence-backed non-PR Review: GitHub Issues to lefttosolve2/open-math-agents as 0thernes.
.DESCRIPTION
  Defaults to interactive confirmation per issue (or -DryRun to preview without posting).
  Requires an active `gh auth login` session for GitHub account `0thernes`.
  Does NOT submit the tools/lint.py:600 security advisory publicly (use GitHub Private Security Advisories instead).
#>
[CmdletBinding()]
param(
  [switch]$DryRun
)
$ErrorActionPreference = "Stop"
$Repo = "lefttosolve2/open-math-agents"
$Dir = $PSScriptRoot

$Issues = @(
  @{
    Title = "Review: wp-what-is-the-smallest-skewes-s-number — offset Li(2)=0 collapses Skewes's number to 2 (PR #213545)"
    BodyFile = Join-Path $Dir "REVIEW_wp_skewes_pr213545.md"
  },
  @{
    Title = "Review: mo-263955 — T2Space and sierpinskiExponential on Opens X constructively force X = empty"
    BodyFile = Join-Path $Dir "REVIEW_mo_263955.md"
  },
  @{
    Title = "Review: arxiv-2509.03544 — exact dihedral counts, universal [G'',G]=1 no-go, and minimal S_4 16^m tower"
    BodyFile = Join-Path $Dir "REVIEW_arxiv_2509_03544.md"
  }
)

foreach ($it in $Issues) {
  if (-not (Test-Path -LiteralPath $it.BodyFile)) {
    throw "Missing issue body file: $($it.BodyFile)"
  }
  Write-Output "------------------------------------------------------------"
  Write-Output "Target Repo: $Repo"
  Write-Output "Title:       $($it.Title)"
  Write-Output "Body File:   $($it.BodyFile)"
  if ($DryRun) {
    Write-Output "[DRY-RUN] Would run: gh issue create --repo $Repo --title `"$($it.Title)`" --body-file `"$($it.BodyFile)`""
    continue
  }
  $ans = Read-Host "Post this Review issue as 0thernes? (y/N)"
  if ($ans -eq "y" -or $ans -eq "Y") {
    gh issue create --repo $Repo --title $it.Title --body-file $it.BodyFile
  } else {
    Write-Output "Skipped."
  }
}
