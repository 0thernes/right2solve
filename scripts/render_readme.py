#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Write README.md from repository counts, or check that it matches.

Digits outside generated regions, fenced code, and inline code are rejected.
The axiom block must match `lean/AXIOMS_VERBATIM.txt` byte for byte.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
README = ROOT / "README.md"
AXIOMS = ROOT / "lean" / "AXIOMS_VERBATIM.txt"
FINDINGS = ROOT / "findings.json"
LIMITATIONS = ROOT / "LIMITATIONS.md"
VERSION = ROOT / "VERSION"


def lean_counts() -> dict[str, int]:
    files = [
        path
        for path in ROOT.rglob("*.lean")
        if ".git" not in path.parts and ".lake" not in path.parts
    ]
    packages = [
        path
        for path in ROOT.rglob("lakefile.toml")
        if ".lake" not in path.parts
    ]
    theorem = re.compile(r"^\s*(?:public\s+)?theorem\s+\S+", re.M)
    theorems = 0
    for path in files:
        if path.name in {"Challenge.lean", "PalomarChallenge.lean"}:
            continue
        if any(part in {"data", "lts_snapshot", "fixtures"} for part in path.parts):
            continue
        theorems += len(theorem.findall(path.read_text(encoding="utf-8", errors="replace")))
    return {
        "lean_files": len(files),
        "lake_packages": len(packages),
        "theorem_declarations": theorems,
    }


def headline() -> str:
    counts = lean_counts()
    findings = json.loads(FINDINGS.read_text(encoding="utf-8"))
    summary = findings["counts"]
    version = VERSION.read_text(encoding="utf-8").strip()
    toolchain = (ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    limitations = LIMITATIONS.read_text(encoding="utf-8")
    notice = "Independent scientific & forensic audit — not peer reviewed"
    if notice not in limitations:
        raise SystemExit("LIMITATIONS.md is missing the epistemic notice")
    mega = "0 / 2,000"
    if mega not in limitations:
        raise SystemExit("LIMITATIONS.md is missing the Mega-Atlas line")
    kind_bits = ", ".join(
        f"{label} {summary['by_kind_label'][label]}"
        for label in summary["by_kind_label"]
    )
    status_bits = ", ".join(
        f"{name} {value}" for name, value in summary["by_status"].items()
    )
    lines = [
        f"- Version: `{version}` (`VERSION`).",
        f"- Lean toolchain for the scoring package: `{toolchain}`.",
        f"- Lean files: {counts['lean_files']}.",
        f"- Lake packages: {counts['lake_packages']}.",
        f"- Theorem declarations outside challenge stubs and upstream snapshots: {counts['theorem_declarations']}.",
        f"- Mathematical findings in `findings.json`: {summary['total']}.",
        f"- By kind: {kind_bits}.",
        f"- By status: {status_bits}.",
        f"- LTS-ready (`tools/check.sh` executed here): {summary['lts_ready']}.",
        f"- Drop-ins prepared and not executed: {summary['drop_in_prepared']}.",
        f"- LeftToSolve commit recorded in the registry: `{findings['lts_commit']}`.",
        f"- Epistemic notice, copied from `LIMITATIONS.md`: {notice}. Mega-Atlas grand problems retired there: {mega}.",
        f"- Axiom lines in `lean/AXIOMS_VERBATIM.txt`: {sum(1 for line in AXIOMS.read_text(encoding='utf-8').splitlines() if line.strip())}.",
    ]
    return "\n".join(lines)


def axiom_block() -> str:
    body = AXIOMS.read_text(encoding="utf-8").strip("\n")
    return (
        "<!-- LEAN_AXIOMS_START -->\n```text\n" + body + "\n```\n<!-- LEAN_AXIOMS_END -->"
    )


def render() -> str:
    version = VERSION.read_text(encoding="utf-8").strip()
    head = headline()
    return f"""# Right2Solve

<!-- HEADLINE_NUMBERS_START -->
[![Version](https://img.shields.io/badge/version-{version}-informational.svg)](VERSION)
[![License: Apache-2.0](https://img.shields.io/badge/code-Apache--2.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/papers%20%26%20docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

**Maintenance status:** `active-development`.

{head}
<!-- HEADLINE_NUMBERS_END -->

Zero-Mathlib Lean scoring verification and a mathematical audit of public
LeftToSolve statements and proofs (`lefttosolve2/open-math-agents`). Author:
Alexander Stephen Donahue, GitHub `0thernes`. The code license is
[LICENSE](LICENSE). Manuscripts and docs use [LICENSE-DOCS](LICENSE-DOCS).

Where `lefttosolve.com` leads on throughput, crowd scale, and confirmed
problem families is stated in [LIMITATIONS.md](LIMITATIONS.md), in both the
arena and referee readings. The longer pillar writeup is archived at
[docs/readme-v1.3.0.md](docs/readme-v1.3.0.md).

![0thernes vs the live LTS top 10 and all of LTS, Dec 9 2026](paper/figures/fig1_ormec_composite.png)

## Quickstart

```bash
git clone https://github.com/0thernes/right2solve.git
cd right2solve
python3 scripts/build_datasets.py --verify-only
python3 scripts/verify_scoring_oracle.py
python3 scripts/build_findings.py
python3 scripts/lean_hygiene.py
(cd lean && lake build --wfail && lake env lean VerifyAxioms.lean)
bash scripts/build_all_lean.sh
```

`lake build` uses each package's default targets. Challenge files that contain
intentional `sorry` stubs are not default targets. `scripts/lean_hygiene.py`
rejects `sorry`, `admit`, `native_decide`, and custom `axiom` declarations in
proof modules.

## Verify

- Scoring axioms: `python3 scripts/check_readme_axioms.py` compares the block
  below with `lean/AXIOMS_VERBATIM.txt`.
- Every headline package that ships `VerifyAxioms.lean`:
  `bash scripts/axiom_report.sh`.
- Findings: `python3 scripts/build_findings.py` refreshes
  [FINDINGS.md](FINDINGS.md), [findings.json](findings.json), and
  [findings.csv](findings.csv).
- This README: `python3 scripts/render_readme.py --check`.
- LeftToSolve drop-ins that are actually prepared live in
  [lts-compat/](lts-compat/README.md). None are marked ready until
  `tools/check.sh` has been run.

## Usage

```bash
cd web && npm run dev
just data
just lean
just findings
just hygiene
bash scripts/verify_lean_six_kernels.sh
mkdir -p paper/build && tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs
```

Out-of-range query parameters on the read-only JSON routes are rejected.
`/api/live-delta` falls back to the pinned baseline when the upstream does
not answer. See [REPLICATION.md](REPLICATION.md) and [justfile](justfile).

## Links

- [FINDINGS.md](FINDINGS.md) — mathematical findings, kinds, and LTS-ready marks
- [lts-compat/README.md](lts-compat/README.md) — LeftToSolve drop-in lane
- [CLAIMS.md](CLAIMS.md) — local claim ledger
- [LIMITATIONS.md](LIMITATIONS.md) — epistemic boundaries
- [REPLICATION.md](REPLICATION.md) — replay steps
- [NOTICE](NOTICE) — Apache notice
- [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json)

## Scoring axiom receipt

{axiom_block()}
"""


def stray_digits(text: str) -> list[str]:
    stripped = text
    stripped = re.sub(
        r"<!-- HEADLINE_NUMBERS_START -->.*?<!-- HEADLINE_NUMBERS_END -->",
        "",
        stripped,
        flags=re.S,
    )
    stripped = re.sub(
        r"<!-- LEAN_AXIOMS_START -->.*?<!-- LEAN_AXIOMS_END -->",
        "",
        stripped,
        flags=re.S,
    )
    stripped = re.sub(r"```.*?```", "", stripped, flags=re.S)
    stripped = re.sub(r"`[^`\n]*`", "", stripped)
    stripped = re.sub(r"\[[^\]]*\]\([^)]*\)", "", stripped)
    stripped = re.sub(r"https?://\S+", "", stripped)
    stripped = stripped.replace("Right2Solve", "")
    hits = []
    for lineno, line in enumerate(stripped.splitlines(), 1):
        if re.search(r"\d", line):
            hits.append(f"{lineno}:{line.strip()}")
    return hits


def main() -> int:
    check = "--check" in sys.argv
    rendered = render()
    hits = stray_digits(rendered)
    if hits:
        print("FAIL: digits outside generated regions", file=sys.stderr)
        for hit in hits:
            print(hit, file=sys.stderr)
        return 1
    axioms = AXIOMS.read_text(encoding="utf-8").strip("\n")
    if axioms not in rendered:
        print("FAIL: axiom block drifted", file=sys.stderr)
        return 1
    if check:
        current = README.read_text(encoding="utf-8")
        if current != rendered:
            print("FAIL: README.md drifted from scripts/render_readme.py", file=sys.stderr)
            return 1
        print("PASS: README.md matches the renderer")
        return 0
    README.write_text(rendered, encoding="utf-8")
    print(f"wrote {README}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
