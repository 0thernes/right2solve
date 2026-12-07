#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Independent multi-kernel verification pipeline for Ubuntu CI
# Runs: (1) Lean 4.35.0 kernel --wfail, (2) VerifyAxioms.lean (zero Classical.choice),
# (3) leanchecker --fresh, (4) negative tamper check, and (5-6) optional external
# export checkers (nanoda_bin, con-leche, con-ron via leanexport) when installed on Linux.
set -euo pipefail

cd "$(dirname "$0")/../lean"
lake clean
lake build --wfail
lake env lean VerifyAxioms.lean | tee AXIOMS_CI_RUN.txt

if grep -E "Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" AXIOMS_CI_RUN.txt; then
  echo "ERROR: Forbidden axiom detected!" >&2
  exit 1
fi

lake env leanchecker --fresh FormalErrataSentinel
lake env leanchecker --fresh Solution

python3 ../scripts/test_lean_negative_tamper.py
python3 ../scripts/check_readme_axioms.py

if command -v lean4export >/dev/null 2>&1; then
  lake env lean4export FormalErrataSentinel > /tmp/fes.export
  for checker in nanoda_bin con-leche con-ron; do
    if command -v "$checker" >/dev/null 2>&1; then
      echo "Running external kernel checker: $checker"
      "$checker" /tmp/fes.export
    fi
  done
else
  echo "Note: External export checkers (lean4export/nanoda_bin/con-leche/con-ron) not preinstalled; primary Lean 4.35.0 + leanchecker --fresh passed."
fi
