#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
#
# Full 6-kernel Lean 4.35.0 verification, zero-Classical.choice axiom audit,
# Palomar Challenge/Solution comparator, and live negative tamper rejection gate.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

export PATH="$HOME/.elan/bin:$PATH"
if command -v lean >/dev/null 2>&1; then
  TC_BIN="$(dirname "$(command -v lean)")"
  export PATH="$TC_BIN:$PATH"
fi

TMP_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

cd "$LEAN_DIR"

echo "[1/8] Building default Lean 4.35.0 targets (--wfail) + statement-only Challenge..."
lake build --wfail
lake build Challenge

echo "[2/8] Auditing #print axioms (0 Classical.choice, 0 sorryAx, 0 _native)..."
lake env lean VerifyAxioms.lean > "$TMP_DIR/live_axioms.txt"
python3 "$ROOT/scripts/check_readme_axioms.py"
if grep -qE "Classical\.choice|sorryAx|ofReduceBool|trustCompiler|_native" "$TMP_DIR/live_axioms.txt"; then
  echo "FAIL: Forbidden axiom or Classical.choice detected!" >&2
  exit 1
fi

echo "[3/8] Replaying with leanchecker --fresh (Right2SolveScoring & Solution)..."
lake env leanchecker --fresh Right2SolveScoring
lake env leanchecker --fresh Solution

echo "[4/8] Replaying with leanchecker-paranoid --fresh (Solution)..."
lake env leanchecker-paranoid --fresh Solution

echo "[5/8] Exporting Solution theorems via leanexport and checking Rust kernels (con-leche, con-ron, nanoda_bin)..."
mapfile -t THEOREMS < <(python3 -c "import json; print('\n'.join(json.load(open('comparator.json'))['theorem_names']))")
EXPORT_FILE="$TMP_DIR/solution.export"
lake env leanexport Solution -- "${THEOREMS[@]}" > "$EXPORT_FILE"
test -s "$EXPORT_FILE"

lake env con-leche --verified "$EXPORT_FILE"
lake env con-ron --verified "$EXPORT_FILE"

NANODA_CFG="$TMP_DIR/nanoda_config.json"
python3 - <<PYEOF
import json
from pathlib import Path
cfg = {
    "export_file_path": "${EXPORT_FILE}".replace("\\\\", "/"),
    "use_stdin": False,
    "permitted_axioms": ["propext", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
}
Path("${NANODA_CFG}").write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
PYEOF
lake env nanoda_bin "$NANODA_CFG"

echo "[6/8] Running lake check --paranoid & lake comparator --config comparator.json --paranoid..."
if command -v bwrap >/dev/null 2>&1; then
  lake check --paranoid
  lake comparator --config comparator.json --paranoid
else
  echo "  [WARN] bwrap not installed; skipping sandboxed lake check/comparator (covered on Ubuntu CI)."
fi

echo "[7/8] Running live negative tamper rejection gates (sorry, custom axiom, false theorem)..."
cat > "$TMP_DIR/TamperSorry.lean" <<'LEANEOF'
import Right2SolveScoring
open Right2SolveScoring
theorem tamper_sorry :
    ormec1000 othernesMetrics 0 0 0 100 > ormec1000 jleguinaMetrics 0 0 0 100 := by
  sorry
#print axioms tamper_sorry
LEANEOF
lake env lean "$TMP_DIR/TamperSorry.lean" > "$TMP_DIR/tamper_sorry.out" 2>&1 || true
grep -q "sorryAx" "$TMP_DIR/tamper_sorry.out"
if python3 - "$ROOT/scripts" "$TMP_DIR/tamper_sorry.out" <<'PYEOF'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from check_readme_axioms import verify_axioms_text
verify_axioms_text(Path(sys.argv[2]).read_text(encoding="utf-8"), expected_count=None)
PYEOF
then
  echo "FAIL: verify_axioms_text accepted sorryAx tamper!" >&2
  exit 1
fi

cat > "$TMP_DIR/TamperAxiom.lean" <<'LEANEOF'
import Right2SolveScoring
open Right2SolveScoring
axiom bogus_tamper_axiom : False
theorem tamper_axiom :
    ormec1000 othernesMetrics 0 0 0 100 > ormec1000 jleguinaMetrics 0 0 0 100 :=
  False.elim bogus_tamper_axiom
#print axioms tamper_axiom
LEANEOF
lake env lean "$TMP_DIR/TamperAxiom.lean" > "$TMP_DIR/tamper_axiom.out" 2>&1 || true
grep -q "bogus_tamper_axiom" "$TMP_DIR/tamper_axiom.out"
if python3 - "$ROOT/scripts" "$TMP_DIR/tamper_axiom.out" <<'PYEOF'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from check_readme_axioms import verify_axioms_text
verify_axioms_text(Path(sys.argv[2]).read_text(encoding="utf-8"), expected_count=None)
PYEOF
then
  echo "FAIL: verify_axioms_text accepted bogus_tamper_axiom tamper!" >&2
  exit 1
fi

cat > "$TMP_DIR/TamperFalse.lean" <<'LEANEOF'
import Right2SolveScoring
open Right2SolveScoring
theorem tamper_false :
    ormec1000 othernesMetrics 0 0 0 100 > ormec1000 jleguinaMetrics 0 0 0 100 := by
  decide
LEANEOF
if lake env lean "$TMP_DIR/TamperFalse.lean" > "$TMP_DIR/tamper_false.out" 2>&1; then
  echo "FAIL: Lean kernel accepted false theorem!" >&2
  exit 1
fi

if command -v bwrap >/dev/null 2>&1; then
  cp -r "$LEAN_DIR" "$TMP_DIR/lean_tamper"
  python3 - <<PYEOF
from pathlib import Path
p = Path("${TMP_DIR}/lean_tamper/Solution.lean")
src = p.read_text(encoding="utf-8")
old = "  othernes_dominates_simplex_le50"
assert old in src
p.write_text(src.replace(old, "  by sorry", 1), encoding="utf-8")
PYEOF
  (cd "$TMP_DIR/lean_tamper" && lake build Solution >/dev/null 2>&1 && ! lake comparator --config comparator.json --paranoid)
fi

echo "[8/8] Auditing Lean trust-base hygiene (module headers, zero sorry/native_decide/unsafe/partial/@[extern])..."
python3 - <<PYEOF
import re
from pathlib import Path

lean_dir = Path("${LEAN_DIR}")
for lf in sorted(lean_dir.rglob("*.lean")):
    if ".lake" in lf.parts:
        continue
    raw = lf.read_text(encoding="utf-8")
    first_line = raw.splitlines()[0].strip() if raw.splitlines() else ""
    assert first_line == "module", f"{lf} missing 'module' on line 1"
    if lf.name in ("Challenge.lean", "VerifyAxioms.lean"):
        continue
    code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for pat in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b", r"@\[extern", r"@\[implemented_by", r"^\s*axiom\s+"):
        assert not re.search(pat, code, re.M), f"Forbidden pattern {pat} in {lf}"
print("PASS: All 6-kernel checks, Palomar comparator, and live negative tamper gates succeeded.")
PYEOF
