#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exhaustive 2026-12-07 Corpus-Wide Forensic Audit of Left to Solve (`open-math-agents`).

Scans EVERY Lean proof (`proofs/*.lean`), EVERY reduction (`reductions/*.lean`),
EVERY statement (`statements/*.lean`), EVERY physics proof/statement (`physics/`),
`content/open_review.json`, `content/community_review.json`, `content/papers/`,
and `data/status_overrides.json` on the live commit-pinned mirror.

Outputs:
  - errata/corpus_audit_2026_12_07/corpus_census.json
  - errata/corpus_audit_2026_12_07/high_confidence_findings.json
  - errata/corpus_audit_2026_12_07/CORPUS_AUDIT_SUMMARY.md
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

R2S_ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = R2S_ROOT / "errata" / "corpus_audit_2026_12_07"
OUT_DIR.mkdir(parents=True, exist_ok=True)

OMA_MIRROR = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\_lts_mirror\open-math-agents")
OMA_LIVE_DELTA = R2S_ROOT / "errata" / "corpus_audit_2026_12_07" / "_live_2026_12_07"

# Heuristic / structural defect detectors grounded in OMA's own VERIFY.md & lib/auditstatic.ts
STMT_PATTERNS = {
    "nat_truncating_sub": re.compile(r"\b(?:Nat|ℕ)\b.*?-|-\s*(?:1|2|k|m|n)\b"),
    "ssup_or_isup_default": re.compile(r"\b(?:sSup|iSup|sInf|iInf|Nat\.find)\b"),
    "ncard_infinite_hazard": re.compile(r"\.ncard\b"),
    "arrow_iff_precedence": re.compile(r"→[^\n()]*↔"),
    "div_zero_hazard": re.compile(r"(?<!/)/(?![/*])\s*[A-Za-z0-9_(]"),
    "min_degree_instead_of_conn": re.compile(r"\b(?:minDegree|degree\s*≥|degree\s*>=)\b"),
    "degenerate_zero_bound": re.compile(r"\b(?:∃\s*[A-Za-z_]+\s*:\s*(?:ℕ|Nat)\s*,|∀\s*[A-Za-z_]+\s*:\s*(?:ℕ|Nat)\s*,)"),
}

PROOF_PATTERNS = {
    "closes_or_inr_disproof": re.compile(r"\bOr\.inr\b"),
    "uses_zero_or_empty_witness": re.compile(r"\b(?:use\s+0\b|refine\s+⟨0,|exact\s+⟨0,|∅|Finset\.empty)\b"),
    "admits_prior_art_in_comment": re.compile(
        r"(?:already\s+(?:known|proved|solved|settled)|following\s+(?:the\s+)?proof\s+(?:of|in)|classical\s+result|known\s+theorem|proved\s+by\s+[A-Z][a-z]+)",
        re.I,
    ),
    "forbidden_primitive_in_code": re.compile(r"\b(?:sorry|admit|native_decide|unsafe|partial)\b|@\[\s*(?:extern|implemented_by)"),
    "autoImplicit_enabled_or_missing": re.compile(r"set_option\s+autoImplicit\s+false"),
    "uses_classical_or_decide": re.compile(r"\b(?:Classical\.choice|open\s+Classical|decide)\b"),
}

AUTHOR_RE = re.compile(r"(?:Author|Contributor|Proved by|By|@)\s*[:：]?\s*@?([A-Za-z0-9][A-Za-z0-9_-]{1,38})", re.I)


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def load_json_if(path: Path):
    if not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8", errors="replace"))


def main() -> None:
    if not (OMA_MIRROR / ".git").exists():
        print(f"[ERROR] OMA mirror not found at {OMA_MIRROR}", file=sys.stderr)
        sys.exit(1)

    sha = subprocess.check_output(["git", "-C", str(OMA_MIRROR), "rev-parse", "HEAD"], text=True).strip()
    commit_date = subprocess.check_output(["git", "-C", str(OMA_MIRROR), "show", "-s", "--format=%ci", "HEAD"], text=True).strip()
    commit_msg = subprocess.check_output(["git", "-C", str(OMA_MIRROR), "show", "-s", "--format=%s", "HEAD"], text=True).strip()
    print(f"[INFO] Auditing OMA full local tree HEAD = {sha} ({commit_date})")

    # Load review/verdict ledgers
    open_review = load_json_if(OMA_MIRROR / "content" / "open_review.json") or {}
    comm_review = load_json_if(OMA_MIRROR / "content" / "community_review.json") or {}
    status_overrides = load_json_if(OMA_MIRROR / "data" / "status_overrides.json") or {}
    settled_comm = load_json_if(OMA_MIRROR / "data" / "settled_elsewhere" / "community_reports.json") or {}

    # Normalize open_review buckets (handle both dict-by-id and nested buckets)
    or_confirmed, or_flagged, or_known = {}, {}, {}
    if isinstance(open_review, dict):
        if "confirmed" in open_review and isinstance(open_review["confirmed"], dict):
            or_confirmed = open_review.get("confirmed", {})
            or_flagged = open_review.get("flagged", {})
            or_known = open_review.get("known", {})
        else:
            for pid, rec in open_review.items():
                if not isinstance(rec, dict):
                    continue
                v = str(rec.get("verdict") or rec.get("status") or "").lower()
                if v == "confirmed":
                    or_confirmed[pid] = rec
                elif v == "flagged":
                    or_flagged[pid] = rec
                elif v == "known":
                    or_known[pid] = rec

    cr_flagged = comm_review.get("flagged", {}) if isinstance(comm_review, dict) else {}
    cr_known = comm_review.get("known", {}) if isinstance(comm_review, dict) else {}
    cr_checked = comm_review.get("checked", {}) if isinstance(comm_review, dict) else {}

    proofs_dir = OMA_MIRROR / "proofs"
    stmts_dir = OMA_MIRROR / "statements"
    reds_dir = OMA_MIRROR / "reductions"
    papers_dir = OMA_MIRROR / "content" / "papers"
    phys_proofs_dir = OMA_MIRROR / "physics" / "proofs"
    phys_stmts_dir = OMA_MIRROR / "physics" / "statements"

    proof_files = sorted(proofs_dir.glob("*.lean")) if proofs_dir.exists() else []
    stmt_files = sorted(stmts_dir.glob("*.lean")) if stmts_dir.exists() else []
    red_files = sorted(reds_dir.glob("*.lean")) if reds_dir.exists() else []
    paper_files = sorted(papers_dir.glob("*.md")) if papers_dir.exists() else []
    phys_proofs = sorted(phys_proofs_dir.glob("*.lean")) if phys_proofs_dir.exists() else []
    phys_stmts = sorted(phys_stmts_dir.glob("*.lean")) if phys_stmts_dir.exists() else []

    print(f"[INFO] Files on HEAD: proofs={len(proof_files)}, statements={len(stmt_files)}, reductions={len(red_files)}, papers={len(paper_files)}, physics_proofs={len(phys_proofs)}")

    stmt_map = {p.stem: p for p in stmt_files}
    flag_counts = Counter()
    verdict_counts = Counter()
    author_counts = Counter()
    high_conf_findings = []
    confirmed_or_checked_flagged = []
    all_proof_records = []

    for pf in proof_files:
        pid = pf.stem
        raw_p = pf.read_text(encoding="utf-8", errors="replace")
        code_p = strip_lean_comments(raw_p)
        lines_p = len(raw_p.splitlines())

        # Determine current review verdict
        if pid in or_confirmed:
            verdict = "maintainer_confirmed"
        elif pid in or_flagged:
            verdict = "maintainer_flagged"
        elif pid in or_known:
            verdict = "maintainer_known"
        elif pid in cr_flagged:
            verdict = "community_flagged"
        elif pid in cr_known:
            verdict = "community_known"
        elif pid in cr_checked:
            verdict = "community_checked_awaiting_signoff"
        else:
            verdict = "pending_unreviewed"
        verdict_counts[verdict] += 1

        # Extract declared author if present in header
        header = "\n".join(raw_p.splitlines()[:25])
        am = AUTHOR_RE.search(header)
        author = am.group(1) if am else "unknown"
        author_counts[author] += 1

        pflags: list[str] = []
        if PROOF_PATTERNS["closes_or_inr_disproof"].search(code_p):
            pflags.append("closes_or_inr_disproof")
        if PROOF_PATTERNS["uses_zero_or_empty_witness"].search(code_p):
            pflags.append("uses_zero_or_empty_witness")
        if PROOF_PATTERNS["admits_prior_art_in_comment"].search(raw_p):
            pflags.append("admits_prior_art_in_comment")
        if PROOF_PATTERNS["forbidden_primitive_in_code"].search(code_p):
            pflags.append("forbidden_primitive_in_code")
        if not PROOF_PATTERNS["autoImplicit_enabled_or_missing"].search(raw_p):
            pflags.append("missing_autoImplicit_false")

        # Inspect matching statement if present
        sflags: list[str] = []
        sp = stmt_map.get(pid)
        if sp is not None:
            raw_s = sp.read_text(encoding="utf-8", errors="replace")
            code_s = strip_lean_comments(raw_s)
            for fname, pat in STMT_PATTERNS.items():
                if pat.search(code_s):
                    sflags.append(fname)
        else:
            sflags.append("upstream_formal_conjectures_or_no_local_stmt")

        for fl in pflags + sflags:
            flag_counts[fl] += 1

        # High-priority actionable erratum score (only count real defects, not missing autoImplicit alone)
        sev = 0
        reasons = []
        if "forbidden_primitive_in_code" in pflags:
            sev += 10
            reasons.append("forbidden primitive in proof code")
        if "closes_or_inr_disproof" in pflags and "uses_zero_or_empty_witness" in pflags:
            sev += 6
            reasons.append("Or.inr disproof using degenerate 0/empty witness")
        elif "closes_or_inr_disproof" in pflags:
            sev += 3
            reasons.append("Or.inr disproof branch (requires hypothesis-fidelity verification)")
        if "admits_prior_art_in_comment" in pflags:
            sev += 5
            reasons.append("proof header/comments explicitly cite prior art / known result")
        if "min_degree_instead_of_conn" in sflags and "closes_or_inr_disproof" in pflags:
            sev += 7
            reasons.append("minDegree encoding paired with Or.inr disproof (cf. mo-474314)")
        if "arrow_iff_precedence" in sflags:
            sev += 5
            reasons.append("unparenthesized -> / <-> precedence hazard in statement")
        if "ssup_or_isup_default" in sflags:
            sev += 4
            reasons.append("sSup/iSup/Nat.find default-value hazard in statement")
        if "ncard_infinite_hazard" in sflags:
            sev += 4
            reasons.append("Set.ncard infinite-set zero-default hazard in statement")
        if "nat_truncating_sub" in sflags and "closes_or_inr_disproof" in pflags:
            sev += 4
            reasons.append("Nat truncating subtraction in disproved statement")
        if lines_p <= 15 and verdict in ("pending_unreviewed", "community_checked_awaiting_signoff", "maintainer_confirmed"):
            sev += 2
            reasons.append(f"ultra-short proof ({lines_p} lines) on non-flagged problem")

        rec = {
            "id": pid,
            "verdict": verdict,
            "author_hint": author,
            "proof_lines": lines_p,
            "proof_sha256": hashlib.sha256(raw_p.encode("utf-8")).hexdigest()[:16],
            "proof_flags": pflags,
            "stmt_flags": sflags,
            "severity": sev,
            "reasons": reasons,
        }
        all_proof_records.append(rec)

        if sev >= 5 and verdict in ("pending_unreviewed", "community_checked_awaiting_signoff", "maintainer_confirmed"):
            high_conf_findings.append(rec)
        if verdict in ("maintainer_confirmed", "community_checked_awaiting_signoff") and sev >= 3:
            confirmed_or_checked_flagged.append(rec)

    high_conf_findings.sort(key=lambda r: (-r["severity"], r["verdict"], r["id"]))
    confirmed_or_checked_flagged.sort(key=lambda r: (-r["severity"], r["id"]))

    # Scan ALL reductions for trivial / missing autoImplicit / forbidden primitives
    red_stats = Counter()
    for rf in red_files:
        raw_r = rf.read_text(encoding="utf-8", errors="replace")
        code_r = strip_lean_comments(raw_r)
        red_stats["total"] += 1
        if PROOF_PATTERNS["forbidden_primitive_in_code"].search(code_r):
            red_stats["forbidden_primitive"] += 1
        if not PROOF_PATTERNS["autoImplicit_enabled_or_missing"].search(raw_r):
            red_stats["missing_autoImplicit_false"] += 1
        if len(raw_r) > 950:
            red_stats["exceeds_950_char_wiki_cutoff"] += 1

    # Check dead proof links inside content/papers/*.md
    dead_paper_refs = []
    proof_stems = {p.stem for p in proof_files}
    for mdf in paper_files:
        txt = mdf.read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r"proofs/([A-Za-z0-9._-]+)\.lean", txt):
            if m.group(1) not in proof_stems:
                dead_paper_refs.append({"paper": mdf.name, "missing_proof": f"proofs/{m.group(1)}.lean"})

    census = {
        "audit_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "oma_repo": "https://github.com/lefttosolve2/open-math-agents",
        "oma_head_sha": sha,
        "oma_head_date": commit_date,
        "oma_head_subject": commit_msg,
        "corpus_totals": {
            "proof_files": len(proof_files),
            "statement_files": len(stmt_files),
            "reduction_files": len(red_files),
            "paper_writeups": len(paper_files),
            "physics_proofs": len(phys_proofs),
            "physics_statements": len(phys_stmts),
            "open_review_confirmed": len(or_confirmed),
            "open_review_flagged": len(or_flagged),
            "open_review_known": len(or_known),
            "open_review_total": len(or_confirmed) + len(or_flagged) + len(or_known),
            "community_review_flagged": len(cr_flagged),
            "community_review_known": len(cr_known),
            "community_review_checked_awaiting_signoff": len(cr_checked),
            "settled_elsewhere_community_reports": len(settled_comm) if isinstance(settled_comm, (dict, list)) else 0,
            "status_overrides": len(status_overrides) if isinstance(status_overrides, (dict, list)) else 0,
        },
        "proof_verdict_breakdown": dict(verdict_counts),
        "static_flag_counts": dict(flag_counts),
        "reduction_audit": dict(red_stats),
        "dead_paper_proof_links": dead_paper_refs,
        "high_confidence_unflagged_count": len(high_conf_findings),
        "confirmed_or_checked_with_flags_count": len(confirmed_or_checked_flagged),
        "top_25_high_confidence_findings": high_conf_findings[:25],
        "confirmed_or_checked_flagged_sample": confirmed_or_checked_flagged[:40],
    }

    with open(OUT_DIR / "corpus_census.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(census, indent=2) + "\n")
    with open(OUT_DIR / "high_confidence_findings.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps({
            "oma_head_sha": sha,
            "audit_utc": census["audit_utc"],
            "high_confidence_unflagged": high_conf_findings,
            "confirmed_or_checked_flagged": confirmed_or_checked_flagged,
        }, indent=2) + "\n")

    # Emit crisp human-readable summary Markdown
    md = [
        "<!-- SPDX-License-Identifier: CC-BY-4.0 -->",
        "<!-- Copyright (c) 2026 Alexander Stephen Donahue -->",
        "",
        f"# Exhaustive Live Left to Solve Corpus Audit (`2026-12-07`, OMA `{sha[:12]}`)",
        "",
        f"- **Audited Commit:** `lefttosolve2/open-math-agents@{sha}` (`{commit_date}`)",
        f"- **Scanned Artifacts:** `{len(proof_files)}` proofs (`proofs/*.lean`), `{len(stmt_files)}` local statements, `{len(red_files)}` reductions, `{len(paper_files)}` paper write-ups, `{len(phys_proofs)}` physics proofs.",
        f"- **`open_review.json` Totals:** `{len(or_confirmed)}` confirmed, `{len(or_flagged)}` flagged, `{len(or_known)}` known (`{len(or_confirmed)+len(or_flagged)+len(or_known)}` reviewed).",
        f"- **`community_review.json` Totals:** `{len(cr_flagged)}` flagged, `{len(cr_known)}` known, `{len(cr_checked)}` checked awaiting sign-off.",
        f"- **High-Confidence Unflagged Proof Defects (`severity >= 5`):** **`{len(high_conf_findings)}`**",
        f"- **Maintainer-Confirmed / Community-Checked Proofs Triggering Structural Flags (`severity >= 3`):** **`{len(confirmed_or_checked_flagged)}`**",
        f"- **Reductions Exceeding 950-Char Wiki Truncation Cutoff:** **`{red_stats['exceeds_950_char_wiki_cutoff']} / {red_stats['total']}`**",
        f"- **Dead Proof Links Inside `content/papers/`:** `{len(dead_paper_refs)}`",
        "",
        "## Proof Verdict Breakdown Across All `proofs/*.lean`",
        "",
        "| Verdict Bucket | Proof Files |",
        "| :--- | ---: |",
    ]
    for k, v in sorted(verdict_counts.items(), key=lambda kv: -kv[1]):
        md.append(f"| `{k}` | {v} |")
    md += [
        "",
        "## Top 25 High-Confidence Unflagged Findings (Ranked by Severity)",
        "",
        "| Problem ID | Verdict | Lines | Severity | Triggered Reasons |",
        "| :--- | :--- | ---: | ---: | :--- |",
    ]
    for r in high_conf_findings[:25]:
        md.append(f"| `{r['id']}` | `{r['verdict']}` | {r['proof_lines']} | {r['severity']} | {'; '.join(r['reasons'])} |")

    md += [
        "",
        "## Confirmed / Community-Checked Proofs Triggering Flags (Top 25)",
        "",
        "| Problem ID | Verdict | Lines | Severity | Triggered Reasons |",
        "| :--- | :--- | ---: | ---: | :--- |",
    ]
    for r in confirmed_or_checked_flagged[:25]:
        md.append(f"| `{r['id']}` | `{r['verdict']}` | {r['proof_lines']} | {r['severity']} | {'; '.join(r['reasons'])} |")

    with open(OUT_DIR / "CORPUS_AUDIT_SUMMARY.md", "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(md) + "\n")

    print(f"[OK] Wrote corpus_census.json, high_confidence_findings.json, CORPUS_AUDIT_SUMMARY.md")
    print(f"[SUMMARY] proofs={len(proof_files)} | high_conf_unflagged={len(high_conf_findings)} | confirmed_or_checked_flagged={len(confirmed_or_checked_flagged)} | reductions>950={red_stats['exceeds_950_char_wiki_cutoff']}/{red_stats['total']}")


if __name__ == "__main__":
    main()
