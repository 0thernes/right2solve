"""Verify README.md verbatim #print axioms block matches data/verification/verify_axioms.txt byte-for-byte."""
from __future__ import annotations
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

def main() -> int:
    axioms_path = ROOT / "data" / "verification" / "verify_axioms.txt"
    readme_path = ROOT / "README.md"
    expected = axioms_path.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
    readme = readme_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    m = re.search(r"<!-- AXIOMS_BEGIN -->\s*```text\n(.*?)\n```\s*<!-- AXIOMS_END -->", readme, re.S)
    if not m:
        print("FAIL: README.md missing <!-- AXIOMS_BEGIN --> ... <!-- AXIOMS_END --> block!", file=sys.stderr)
        return 1
    found = m.group(1).strip()
    if found != expected:
        print("FAIL: README.md verbatim axioms block drifted from data/verification/verify_axioms.txt!", file=sys.stderr)
        return 1
    if "Classical.choice" in found or "sorryAx" in found or "ofReduceBool" in found:
        print("FAIL: Forbidden axiom found inside verbatim axioms block!", file=sys.stderr)
        return 1
    lines = [ln for ln in found.splitlines() if ln.startswith("'")]
    if len(lines) != 45:
        print(f"FAIL: Expected 45 audited theorems, found {len(lines)}", file=sys.stderr)
        return 1
    print(f"OK: README.md verbatim #print axioms matches verify_axioms.txt exactly ({len(lines)} theorems, 0 Classical.choice).")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
