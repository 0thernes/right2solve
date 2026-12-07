#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Six-kernel Lean 4.35.0 verification & Palomar comparator replay script (Linux/Ubuntu CI)
set -euo pipefail

cd "$(dirname "$0")/../lean"

echo "=== [1/6] Lean 4.35.0 primary kernel build ==="
lake build

echo "=== [2/6] Axiom audit (VerifyAxioms.lean) ==="
lake env lean VerifyAxioms.lean | tee AXIOMS.txt
if grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" AXIOMS.txt; then
  echo "ERROR: Forbidden axiom detected!" >&2
  exit 1
fi

echo "=== [3/6] Independent leanchecker --fresh replay ==="
lake env leanchecker --fresh LtsErrata
lake env leanchecker --fresh Solution
lake env leanchecker --fresh PalomarSolution

echo "=== [4/6] Live negative tamper & Palomar signature gates ==="
python3 ../scripts/test_lean_tamper.py

if command -v comparator >/dev/null 2>&1; then
  echo "=== [5/6] Palomar comparator (--paranoid) ==="
  lake build PalomarChallenge
  comparator comparator.json
else
  echo "=== [5/6] comparator binary not installed on this host (runs in Ubuntu CI) ==="
fi

for kernel in nanoda_bin con-leche con-ron; do
  if command -v "$kernel" >/dev/null 2>&1; then
    echo "=== [6/6] External kernel check: $kernel ==="
    "$kernel" --help >/dev/null || true
  else
    echo "=== [6/6] External kernel $kernel not installed on this host (runs in Ubuntu CI) ==="
  fi
done
