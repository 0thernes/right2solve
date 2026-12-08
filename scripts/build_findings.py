#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build findings.json, findings.csv, and FINDINGS.md from findings/registry.json.

Refuses `lts_ready: true` unless `check_sh_executed` is true. A prepared
drop-in is written only for rows that set `prepare_drop_in`, and it stays
not-ready until `tools/check.sh` has actually been run.
"""

from __future__ import annotations

import csv
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "findings" / "registry.json"
JSON_OUT = ROOT / "findings.json"
CSV_OUT = ROOT / "findings.csv"
MD_OUT = ROOT / "FINDINGS.md"
COMPAT = ROOT / "lts-compat"

KINDS = {
    "counterexample": "disproof by counterexample",
    "vacuous_hypothesis": "vacuous hypothesis",
    "degenerate_witness": "degenerate witness",
    "statement_drift": "statement drift",
    "erratum_or_typo": "erratum or typo",
}
STATUSES = {"open", "fixed_upstream", "no_longer_applies"}

DROP_IN_A357127 = """\
import OMAStatements.S_oeis_a357127

/-!
Prepared drop-in for `tools/check.sh` on `oeis-a357127`.

Lean pin: `leanprover/lean4:v4.33.1` (see `../lean-toolchain`).
Import and theorem name are what `tools/check.sh` audits for a disproof:
`theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main)`.

The integers are the ones proved, under the same greatest-prime-factor
definition of `a`, by
`LtsErrata.BourasA357127Resolution.bouras_conj2_minimal_nontrivial_refutation`.
This file was not elaborated against `OMAStatements` in the right2solve CI.
Do not treat it as a passed `tools/check.sh` run.
-/

open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := by
  intro h
  have h35 : a 35 = 97 := by
    unfold a A081257
    decide +kernel
  have h61 : a 61 = 97 := by
    unfold a A081257
    decide +kernel
  have hpair : a 35 = a 61 := h35.trans h61.symm
  have hg := (h.2 35 61 (by decide) (by decide) (by decide) hpair).1
  have hgcd : Nat.gcd (35 ^ 2 + 35 + 1) (61 ^ 2 + 61 + 1) = 1261 := by decide
  rw [h35, hgcd] at hg
  norm_num at hg
"""

DROP_IN_A298076 = """\
import OMAStatements.S_oeis_a298076

/-!
Prepared positive-base drop-in for `tools/check.sh` on `oeis-a298076`.

Lean pin: `leanprover/lean4:v4.33.1` (see `../lean-toolchain`).
Replaces the live negative-base sign-flip witness (`b = -2, n = 4`) with the
minimal positive-base cyclotomic counterexample `(b = 12, n = 12)`:
- `12^12 % 12 = 12 % 12` (weak Fermat pseudoprime),
- prime divisors of `12` are `2` (`(12^2-1)/11 = 13`, prime `≡ 1 mod 12`) and
  `3` (`(12^3-1)/11 = 157`, prime `≡ 1 mod 12`),
- yet `5 ∣ (12^12 - 1)/11` via `Phi_4(12) = 145` with `5 % 12 = 5 ≠ 1`.

Matches `LtsErrata.OrdowskiA298076Resolution.ordowski_positive_base_refutation_12_12`.
This file was not elaborated against `OMAStatements` in right2solve CI.
Do not treat it as a passed `tools/check.sh` run.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298076.main) := by
  intro h
  have hiff := h 12 (by decide) 12 (by decide) (by decide)
  have hrhs : (12 : ℤ).natAbs ^ 12 % 12 = (12 : ℤ).natAbs % 12 ∧
      ∀ p : ℕ, p.Prime → p ∣ 12 →
        ∀ q : ℕ, q.Prime → q ∣ (((12 : ℤ) ^ p - 1) / (12 - 1)).natAbs → q % 12 = 1 := by
    refine ⟨by decide, ?_⟩
    intro p hp hpd q hq hqd
    have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hpd
    interval_cases p
    · have h13 : (((12 : ℤ) ^ 2 - 1) / (12 - 1)).natAbs = 13 := by decide
      rw [h13] at hqd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).1 hqd with rfl | rfl
      · exact False.elim (hq.ne_one rfl)
      · decide
    · have h157 : (((12 : ℤ) ^ 3 - 1) / (12 - 1)).natAbs = 157 := by decide
      rw [h157] at hqd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 157)).1 hqd with rfl | rfl
      · exact False.elim (hq.ne_one rfl)
      · decide
    all_goals simp_all [Nat.Prime]
  have h5 := hiff.2 hrhs 5 (by decide)
  norm_num at h5
"""


def theorem_defined(path: Path, name: str) -> bool:
    text = path.read_text(encoding="utf-8")
    return re.search(rf"\btheorem\s+{re.escape(name)}\b", text) is not None


def load_rows() -> tuple[dict, list[dict]]:
    doc = json.loads(REGISTRY.read_text(encoding="utf-8"))
    rows = []
    for raw in doc["findings"]:
        if raw["kind"] not in KINDS:
            raise SystemExit(f"{raw['id']}: unknown kind {raw['kind']}")
        if raw["status"] not in STATUSES:
            raise SystemExit(f"{raw['id']}: unknown status {raw['status']}")
        if raw.get("lts_ready") and not raw.get("check_sh_executed"):
            raise SystemExit(
                f"{raw['id']}: lts_ready requires check_sh_executed "
                "(tools/check.sh was not run in this repository)"
            )
        theorems = []
        for th in raw["lean_theorems"]:
            path = ROOT / th["file"]
            if not path.is_file():
                raise SystemExit(f"{raw['id']}: missing {th['file']}")
            if not theorem_defined(path, th["name"]):
                raise SystemExit(f"{raw['id']}: {th['name']} not in {th['file']}")
            theorems.append(f"{th['file']}#{th['name']}")
        row = {
            "id": raw["id"],
            "lts_id": raw["lts_id"],
            "lts_commit": doc["lts_commit"],
            "lts_commit_date": doc["lts_commit_date"],
            "lts_repository": doc["lts_repository"],
            "lts_file": raw["lts_file"],
            "lts_statement_file": raw["lts_statement_file"],
            "lts_theorem": raw["lts_theorem"],
            "statement_sha256": raw.get("statement_sha256", ""),
            "proof_sha256": raw.get("proof_sha256", ""),
            "claim": raw["claim"],
            "kind": raw["kind"],
            "kind_label": KINDS[raw["kind"]],
            "lean_theorems": theorems,
            "lean_theorem": theorems[0],
            "status": raw["status"],
            "status_reason": raw["status_reason"],
            "lts_ready": bool(raw["lts_ready"]),
            "lts_ready_reason": raw["lts_ready_reason"],
            "prepare_drop_in": bool(raw.get("prepare_drop_in")),
        }
        rows.append(row)
    return doc, rows


def counts(rows: list[dict]) -> dict:
    by_kind = {key: 0 for key in KINDS}
    by_status = {key: 0 for key in sorted(STATUSES)}
    for row in rows:
        by_kind[row["kind"]] += 1
        by_status[row["status"]] += 1
    return {
        "total": len(rows),
        "by_kind": by_kind,
        "by_kind_label": {KINDS[k]: by_kind[k] for k in KINDS},
        "by_status": by_status,
        "lts_ready": sum(1 for row in rows if row["lts_ready"]),
        "drop_in_prepared": sum(1 for row in rows if row["prepare_drop_in"]),
    }


def write_md(doc: dict, rows: list[dict], summary: dict) -> str:
    lines = [
        "# Mathematical findings",
        "",
        "Independent scientific and forensic audit — not peer reviewed. "
        "This table is generated from `findings/registry.json` by "
        "`scripts/build_findings.py`. It records statements and proofs, not "
        "motive. The sealed Rule R7 ledger in `data/audit.json` is a separate "
        "classification and is not rewritten here.",
        "",
        f"LeftToSolve commit `{doc['lts_commit']}` "
        f"(`{doc['lts_commit_date']}`, `{doc['lts_repository']}`).",
        "",
        "## Counts",
        "",
        f"- Findings: {summary['total']}",
        f"- LTS-ready (compiled by `tools/check.sh`): {summary['lts_ready']}",
        f"- Drop-ins prepared but not executed: {summary['drop_in_prepared']}",
        "",
        "| Kind | Count |",
        "| --- | ---: |",
    ]
    for key, label in KINDS.items():
        lines.append(f"| {label} | {summary['by_kind'][key]} |")
    lines += ["", "| Status | Count |", "| --- | ---: |"]
    for key, value in summary["by_status"].items():
        lines.append(f"| {key} | {value} |")
    lines += [
        "",
        "## Index",
        "",
        "| Id | LTS id | Kind | Status | LTS-ready | Lean theorem |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        ready = "yes" if row["lts_ready"] else "no"
        lines.append(
            f"| {row['id']} | `{row['lts_id']}` | {row['kind_label']} | "
            f"{row['status']} | {ready} | `{row['lean_theorems'][0].split('#')[1]}` |"
        )
    lines.append("")
    for row in rows:
        ths = ", ".join(f"`{item}`" for item in row["lean_theorems"])
        lines += [
            f"## {row['id']} `{row['lts_id']}`",
            "",
            f"- **Kind:** {row['kind_label']}",
            f"- **Status:** {row['status']}. {row['status_reason']}",
            f"- **LTS file:** `{row['lts_file']}` at `{row['lts_commit']}`",
            f"- **Statement file:** `{row['lts_statement_file']}`",
            f"- **Theorem:** `{row['lts_theorem']}`",
            f"- **Statement SHA-256:** `{row['statement_sha256'] or 'not recorded'}`",
            f"- **Checked file SHA-256:** `{row['proof_sha256'] or 'not recorded'}`",
            f"- **Lean:** {ths}",
            f"- **LTS-ready:** {'yes' if row['lts_ready'] else 'no'}. {row['lts_ready_reason']}",
            "",
            row["claim"],
            "",
        ]
    return "\n".join(lines) + "\n"


def write_drop_in(rows: list[dict], doc: dict) -> None:
    COMPAT.mkdir(exist_ok=True)
    (COMPAT / "lean-toolchain").write_text(doc["lean_toolchain_lts"] + "\n", encoding="utf-8")
    prepared = [row for row in rows if row["prepare_drop_in"]]
    proof_dir = COMPAT / "proofs"
    proof_dir.mkdir(exist_ok=True)
    written = []
    templates = {
        "oeis-a357127": DROP_IN_A357127,
        "oeis-a298076": DROP_IN_A298076,
    }
    for row in prepared:
        if row["lts_id"] not in templates:
            raise SystemExit(f"no drop-in template for {row['lts_id']}")
        body = templates[row["lts_id"]]
        dest = proof_dir / f"{row['lts_id']}.lean"
        dest.write_bytes(body.encode("utf-8"))
        if "sorry" in body or "admit" in body:
            raise SystemExit("drop-in contains sorry or admit")
        written.append(dest.relative_to(ROOT).as_posix())
    manifest = {
        "lean_toolchain": doc["lean_toolchain_lts"],
        "lts_commit": doc["lts_commit"],
        "lts_ready": [row["lts_id"] for row in rows if row["lts_ready"]],
        "prepared_not_executed": [
            {
                "lts_id": row["lts_id"],
                "theorem": "OMA.disproof",
                "type": f"¬ (type_of% @{row['lts_theorem']})",
                "import": f"OMAStatements.S_{row['lts_id'].replace('-', '_')}",
                "why_not_ready": row["lts_ready_reason"],
            }
            for row in prepared
        ],
        "not_prepared": [
            {"lts_id": row["lts_id"], "why": row["lts_ready_reason"]}
            for row in rows
            if not row["prepare_drop_in"]
        ],
        "files": written,
    }
    (COMPAT / "MANIFEST.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )


def main() -> int:
    doc, rows = load_rows()
    summary = counts(rows)
    payload = {
        "lts_repository": doc["lts_repository"],
        "lts_commit": doc["lts_commit"],
        "lts_commit_date": doc["lts_commit_date"],
        "counts": summary,
        "findings": rows,
    }
    JSON_OUT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    with CSV_OUT.open("w", encoding="utf-8", newline="") as handle:
        fields = [
            "id",
            "lts_id",
            "lts_commit",
            "lts_file",
            "lts_theorem",
            "claim",
            "kind",
            "lean_theorem",
            "status",
            "lts_ready",
            "lts_ready_reason",
        ]
        writer = csv.DictWriter(
            handle, fieldnames=fields, extrasaction="ignore", lineterminator="\n"
        )
        writer.writeheader()
        for row in rows:
            out = dict(row)
            out["lts_ready"] = "true" if row["lts_ready"] else "false"
            out["lean_theorem"] = ";".join(row["lean_theorems"])
            writer.writerow(out)
    MD_OUT.write_text(write_md(doc, rows, summary), encoding="utf-8")
    write_drop_in(rows, doc)
    print(
        f"findings: {summary['total']} "
        f"ready={summary['lts_ready']} "
        f"prepared={summary['drop_in_prepared']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
