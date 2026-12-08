#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Print #print axioms for every package that ships VerifyAxioms.lean.
# Writes the combined log to the path in AXIOM_REPORT (default: axiom-report.txt
# in the current directory).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="${HOME}/.elan/bin:${PATH}"
OUT="${AXIOM_REPORT:-$ROOT/axiom-report.txt}"
: > "$OUT"
fail=0
while IFS= read -r vf; do
  dir="$(dirname "$vf")"
  rel="${dir#"$ROOT"/}"
  {
    echo "===== ${rel}/VerifyAxioms.lean ====="
    if (cd "$dir" && lake env lean VerifyAxioms.lean); then
      echo "PASS ${rel}"
    else
      echo "FAIL ${rel}"
      fail=1
    fi
    echo
  } >> "$OUT"
  tail -n 5 "$OUT"
done < <(find "$ROOT" -name VerifyAxioms.lean -not -path '*/.lake/*' | sort)
echo "axiom report: ${OUT}"
exit "$fail"
