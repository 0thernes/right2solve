#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Report-only static analysis & sanitizer checks (Build Standard B16, B17, B18)
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== [1/4] Rust Clippy (forbid unsafe_code) ==="
cargo clippy --manifest-path oracles/rust-auditor/Cargo.toml --all-targets -- -D warnings

echo "=== [2/4] C++23 ASan + UBSan runtime sanitizer check (Linux/macOS) ==="
if [[ "$(uname -s)" != MINGW* && "$(uname -s)" != CYGWIN* && "$(uname -s)" != MSYS* ]]; then
  g++ -std=c++23 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
    oracles/cpp23-spectral/spectral_audit.cpp -o /tmp/spectral_asan
  /tmp/spectral_asan
  rm -f /tmp/spectral_asan
else
  echo "Skipping -fsanitize=address,undefined on MinGW Windows (runs on Linux CI)"
fi

echo "=== [3/4] Python ruff static lint (report-only) ==="
if command -v ruff >/dev/null 2>&1; then
  ruff check scripts tests || true
fi

echo "=== [4/4] Python mypy typecheck (report-only) ==="
if command -v mypy >/dev/null 2>&1; then
  mypy --ignore-missing-imports scripts || true
fi
