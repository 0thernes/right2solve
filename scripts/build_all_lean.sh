#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Build every zero-Mathlib Lake package with warnings as errors.
# Challenge stubs are not default targets, so this build does not elaborate them.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="${HOME}/.elan/bin:${PATH}"
fail=0
while IFS= read -r lake; do
  dir="$(dirname "$lake")"
  echo "===== lake build --wfail ${dir#"$ROOT"/} ====="
  if ! (cd "$dir" && lake build --wfail); then
    echo "FAIL ${dir#"$ROOT"/}" >&2
    fail=1
  fi
done < <(find "$ROOT" -name lakefile.toml -not -path '*/.lake/*' | sort)
python3 "$ROOT/scripts/lean_hygiene.py" || fail=1
exit "$fail"
