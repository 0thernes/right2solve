# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
<#
.SYNOPSIS
Dry-run-by-default GitHub CLI dispatcher for collegial errata issues in `outreach/`.
Pass `-Execute` ONLY after reviewing each markdown file and authenticating `gh auth login`.
#>
[CmdletBinding()]
param(
    [switch]$Execute
)

$ErrorActionPreference = "Stop"
$OutreachDir = $PSScriptRoot

$Jobs = @(
    @{
        Repo  = "lefttosolve2/open-math-agents"
        Title = "Erratum (E1): Fin.instLT typeclass shadowing invalidates opg-order-invariant-queries (with constructive tw=0 repair)"
        File  = Join-Path $OutreachDir "ISSUE_E1_order_invariant_queries.md"
    },
    @{
        Repo  = "lefttosolve2/open-math-agents"
        Title = "Errata (E2, E3): Unconstrained Prop fields allow trivial solutions/refutations of wpc-hilbert-twelfth-problem and wpc-final-state-conjecture"
        File  = Join-Path $OutreachDir "ISSUE_E2_E3_polarity_collapse.md"
    },
    @{
        Repo  = "lefttosolve2/open-math-agents"
        Title = "Errata (E4, E5, E6): Missing guards / operator-precedence bug causing vacuous disproofs of Manin, Bost, and Holyhedron conjectures"
        File  = Join-Path $OutreachDir "ISSUE_E4_E5_E6_statement_repairs.md"
    },
    @{
        Repo  = "lefttosolve2/open-math-agents"
        Title = "Errata (E7, E8): Inline modus-ponens tools/lint.py bypass on 24 live reductions + placeholder guard & /papers 404 fix"
        File  = Join-Path $OutreachDir "ISSUE_E7_E8_lint_and_placeholders.md"
    },
    @{
        Repo  = "KoaOkano/Theorems-My-Chat-PRoved"
        Title = "Erratum Notice: 8 OEIS proofs mirrored here were flagged upstream in lefttosolve2/open-math-agents"
        File  = Join-Path $OutreachDir "ISSUE_E9_KoaOkano_oeis_errata.md"
    }
)

if ($Execute) {
    gh auth status
    if ($LASTEXITCODE -ne 0) {
        throw "gh CLI is not authenticated. Run 'gh auth login' before passing -Execute."
    }
}

foreach ($j in $Jobs) {
    if (-not (Test-Path -LiteralPath $j.File)) {
        throw "Missing issue body file: $($j.File)"
    }
    if ($Execute) {
        Write-Host "[DISPATCH] Creating issue on $($j.Repo): $($j.Title)"
        gh issue create --repo $j.Repo --title $j.Title --body-file $j.File
    } else {
        Write-Host "[DRY-RUN] gh issue create --repo $($j.Repo) --title `"$($j.Title)`" --body-file `"$($j.File)`""
    }
}

if (-not $Execute) {
    Write-Host "`nDry run complete. Review all drafts above, authenticate 'gh auth login', then re-run with -Execute."
}
