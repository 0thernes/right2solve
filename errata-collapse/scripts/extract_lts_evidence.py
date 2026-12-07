#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Extract deterministic, SHA-256-verified forensic census and E1-E7 errata evidence
from a local read-only snapshot of lefttosolve2/open-math-agents and live wiki API
snapshots. Produces data/lts_corpus_census.json, data/errata_e1_e7_manifest.json,
data/evidence/*.json, and data/MANIFEST.sha256.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_AUDIT_UPSTREAM = REPO_ROOT.parent / "_audit_upstream"

ERRATA_SPECS = [
    {
        "id": "E1",
        "slug": "wpc-hilbert-twelfth-problem",
        "title": "Hilbert's twelfth problem (Kronecker's Jugendtraum) for general number fields",
        "defect_class": "phantom-predicate-record-vacuity",
        "finding_class": "error",
        "statement_credit": "@JosiahMcj",
        "wiki_url": "https://wiki.lefttosolve.com/problem/wpc-hilbert-twelfth-problem",
        "summary": (
            "Structure AnalyticGenerator declares unconstrained Prop fields "
            "isAnalyticOnDomain and specialValuesGenerateAllAbelianExtensions; "
            "the merged 6-line proof instantiates them with True."
        ),
        "lean_module": "LTSErrataCollapse.Hilbert12Erratum",
    },
    {
        "id": "E2",
        "slug": "wpc-final-state-conjecture",
        "title": "Final state conjecture for black holes",
        "defect_class": "unconstrained-abstract-model-record",
        "finding_class": "error",
        "statement_credit": "@ordinarybob",
        "wiki_url": "https://wiki.lefttosolve.com/problem/wpc-final-state-conjecture",
        "summary": (
            "Structure PhysicalModel leaves Data, predicates, and evolvesTo "
            "completely unconstrained; the merged 8-line disproof sets Data := Unit "
            "and evolvesTo := fun _ _ => False."
        ),
        "lean_module": "LTSErrataCollapse.FinalStateErratum",
    },
    {
        "id": "E3",
        "slug": "wp-bost-conjecture",
        "title": "Bost conjecture: the l^1 assembly map is an isomorphism",
        "defect_class": "missing-separation-and-homotopy-axioms",
        "finding_class": "error",
        "statement_credit": "@Tister",
        "wiki_url": "https://wiki.lefttosolve.com/problem/wp-bost-conjecture",
        "summary": (
            "IsModelForFiniteSubgroups omits Hausdorff/CW separation and BostContext "
            "omits homotopy invariance; the merged disproof uses a 2-point indiscrete "
            "space with trivial group PUnit and non-homotopy-invariant Finsupp."
        ),
        "lean_module": "LTSErrataCollapse.BostErratum",
    },
    {
        "id": "E4",
        "slug": "wp-manin-conjecture",
        "title": "Manin conjecture",
        "defect_class": "missing-dimension-guard-n-ge-2",
        "finding_class": "error",
        "statement_credit": "@whiteblueman",
        "proof_credit": "@fisherTURBOSACADO",
        "wiki_url": "https://wiki.lefttosolve.com/problem/wp-manin-conjecture",
        "summary": (
            "main quantifies 1 <= d <= n without n >= 2, allowing n = 1, d = 1, F = X 0 "
            "(a single 0-dimensional point in P^1(Q) with <= 1 rational point)."
        ),
        "lean_module": "LTSErrataCollapse.ManinErratum",
    },
    {
        "id": "E5",
        "slug": "wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron",
        "title": "Lowest number of faces possible for a holyhedron",
        "defect_class": "operator-precedence-wraparound-bug",
        "finding_class": "bug",
        "statement_credit": "@geoffreybyers",
        "proof_credit": "@grigiq",
        "wiki_url": "https://wiki.lefttosolve.com/problem/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron",
        "summary": (
            "Edge non-adjacency guard j + 1 % n != i parses as j + (1 % n) != i, "
            "failing to exempt wrap-around adjacent edges (0, n-1) sharing vertex v 0 "
            "and forcing no n-gon (and hence no holyhedron) to exist."
        ),
        "lean_module": "LTSErrataCollapse.HolyhedronErratum",
    },
    {
        "id": "E6",
        "slug": "opg-order-invariant-queries",
        "title": "Order-invariant first-order queries on bounded-treewidth graphs",
        "defect_class": "typeclass-instance-shadowing-letI",
        "finding_class": "bug",
        "statement_credit": "upstream-statement",
        "wiki_url": "https://wiki.lefttosolve.com/problem/opg-order-invariant-queries",
        "summary": (
            "Line 45 writes 'letI := order; xs 0 < xs 1' on Fin n, where global "
            "Fin.instLT overrides order; IsOrderInvariant phi then holds by rfl for "
            "non-order-invariant phi, falsely disproving the true k=0 collapse theorem."
        ),
        "lean_module": "LTSErrataCollapse.OrderInvariantErratum",
    },
    {
        "id": "E8",
        "slug": "mo-476567",
        "title": "Under what conditions do distances from pivot points uniquely identify a point on a manifold?",
        "defect_class": "unconstrained-subset-and-uncoupled-metric",
        "finding_class": "error",
        "statement_credit": "upstream-statement",
        "wiki_url": "https://wiki.lefttosolve.com/problem/mo-476567",
        "summary": (
            "Quantifies over an arbitrary unconstrained subset S : Set M (allowing "
            "S = empty or singleton with m = 0 pivots, and open ray with m = 1) "
            "and leaves MetricSpace M uncoupled from IsRiemannianManifold; 0 prior "
            "GitHub issues as of 2026-12-07."
        ),
        "lean_module": "LTSErrataCollapse.PivotTriangulationErratum",
    },
]

CONTAMINATION_SLUGS = [
    "mo-172723",
    "erdos-1011",
    "oeis-a022292",
    "erdos-558",
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_out(repo: Path, args: list[str]) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), "-c", "http.sslBackend=openssl", *args])


def extract_credit_from_header(text: str) -> str | None:
    for line in text.splitlines()[:25]:
        m = re.search(r"Credit:\s*(@[A-Za-z0-9_.-]+)", line)
        if m:
            return m.group(1)
    return None


def main() -> int:
    audit_root = Path(os.environ.get("LTS_AUDIT_UPSTREAM", str(DEFAULT_AUDIT_UPSTREAM)))
    oma = audit_root / "oma"
    wiki_dir = audit_root / "wiki_evidence"
    if not oma.exists():
        print(f"ERROR: upstream snapshot not found at {oma}", file=sys.stderr)
        return 2

    head_sha = git_out(oma, ["rev-parse", "HEAD"]).decode("utf-8").strip()
    head_date = git_out(oma, ["show", "-s", "--format=%cI", "HEAD"]).decode("utf-8").strip()

    # Fast tree listing via --name-only (never -l on blobless clones)
    tree_lines = git_out(oma, ["ls-tree", "-r", "--name-only", "HEAD"]).decode("utf-8").splitlines()
    proofs_all = [p for p in tree_lines if p.startswith("proofs/") and p.endswith(".lean")]
    proofs_direct = [p for p in proofs_all if not re.search(r"\.R\d+", Path(p).stem)]
    proofs_steps = [p for p in proofs_all if re.search(r"\.R\d+", Path(p).stem)]
    statements_all = [p for p in tree_lines if p.startswith("statements/") and p.endswith(".lean")]
    reductions_all = [p for p in tree_lines if p.startswith("reductions/") and p.endswith(".lean")]

    proof_slugs = {Path(p).stem for p in proofs_direct}
    stmt_slugs = {Path(p).stem for p in statements_all}
    red_slugs = {Path(p).stem for p in reductions_all}

    open_rev = json.loads((oma / "content" / "open_review.json").read_text(encoding="utf-8"))
    comm_rev = json.loads((oma / "content" / "community_review.json").read_text(encoding="utf-8"))
    audit_solved_path = oma / "tools" / "audit_solved.txt"
    audit_solved_lines = (
        [ln for ln in audit_solved_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if audit_solved_path.exists()
        else []
    )
    placeholders_path = oma / "data" / "placeholders.json"
    placeholders_count = (
        len(json.loads(placeholders_path.read_text(encoding="utf-8")))
        if placeholders_path.exists()
        else 0
    )

    or_confirmed = set(open_rev.get("confirmed", {}).keys())
    or_flagged = set(open_rev.get("flagged", {}).keys())
    or_known = set(open_rev.get("known", {}).keys())
    cr_checked = set(comm_rev.get("checked", {}).keys())
    cr_flagged = set(comm_rev.get("flagged", {}).keys())
    cr_known = set(comm_rev.get("known", {}).keys())

    # Flagged items still present on main
    flagged_with_proof_or_red = sorted(s for s in or_flagged if s in proof_slugs or s in red_slugs)
    flagged_with_stmt = sorted(s for s in or_flagged if s in stmt_slugs)

    # Wikipedia (wp-* / wpc-*) direct proof breakdown
    wp_direct = sorted(s for s in proof_slugs if s.startswith(("wp-", "wpc-")))
    wp_breakdown = {
        "total_direct_proofs": len(wp_direct),
        "flagged": sorted(s for s in wp_direct if s in or_flagged),
        "known": sorted(s for s in wp_direct if s in or_known),
        "confirmed": sorted(s for s in wp_direct if s in or_confirmed),
        "unreviewed": sorted(s for s in wp_direct if s not in or_flagged and s not in or_known and s not in or_confirmed),
    }

    # Cross-review contradictions
    contradictions = []
    for slug in sorted((or_confirmed | or_flagged | or_known) & (cr_checked | cr_flagged | cr_known)):
        ov = "confirmed" if slug in or_confirmed else ("flagged" if slug in or_flagged else "known")
        cv = "checked" if slug in cr_checked else ("flagged" if slug in cr_flagged else "known")
        if (ov == "flagged" and cv == "checked") or (ov == "confirmed" and cv == "flagged"):
            contradictions.append({"slug": slug, "open_review": ov, "community_review": cv})

    census: dict[str, Any] = {
        "snapshot_date_utc": "2026-12-06",
        "upstream_repo": "https://github.com/lefttosolve2/open-math-agents",
        "upstream_commit": head_sha,
        "upstream_commit_date": head_date,
        "tree_counts": {
            "proofs_total_lean": len(proofs_all),
            "proofs_direct_lean": len(proofs_direct),
            "proofs_reduction_steps_lean": len(proofs_steps),
            "statements_lean": len(statements_all),
            "reductions_lean": len(reductions_all),
            "placeholders_json_entries": placeholders_count,
        },
        "open_review": {
            "reviewed_date": open_rev.get("reviewed"),
            "total": len(or_confirmed) + len(or_flagged) + len(or_known),
            "confirmed": len(or_confirmed),
            "flagged": len(or_flagged),
            "known": len(or_known),
            "flagged_still_with_proof_or_reduction_on_main": len(flagged_with_proof_or_red),
            "flagged_still_with_statement_on_main": len(flagged_with_stmt),
        },
        "community_review": {
            "total": len(cr_checked) + len(cr_flagged) + len(cr_known),
            "checked": len(cr_checked),
            "flagged": len(cr_flagged),
            "known": len(cr_known),
        },
        "cross_review_contradictions": contradictions,
        "audit_solved_txt": {
            "nonempty_lines": len(audit_solved_lines),
            "percent_of_proofs_total": round(100.0 * len(audit_solved_lines) / max(1, len(proofs_all)), 2),
        },
        "wikipedia_direct_proofs": {
            "total": wp_breakdown["total_direct_proofs"],
            "flagged_count": len(wp_breakdown["flagged"]),
            "known_count": len(wp_breakdown["known"]),
            "confirmed_count": len(wp_breakdown["confirmed"]),
            "unreviewed_count": len(wp_breakdown["unreviewed"]),
            "unreviewed_slugs": wp_breakdown["unreviewed"],
        },
    }

    evidence_dir = REPO_ROOT / "data" / "evidence"
    evidence_dir.mkdir(parents=True, exist_ok=True)

    errata_records = []
    for spec in ERRATA_SPECS:
        slug = spec["slug"]
        rec = dict(spec)
        for kind in ("statements", "proofs"):
            rel = f"{kind}/{slug}.lean"
            blob = git_out(oma, ["show", f"HEAD:{rel}"])
            txt = blob.decode("utf-8", errors="replace")
            rec[f"{kind}_path"] = rel
            rec[f"{kind}_lines"] = len(txt.splitlines())
            rec[f"{kind}_sha256"] = sha256_bytes(blob)
            cred = extract_credit_from_header(txt)
            if cred:
                rec[f"{kind}_header_credit"] = cred
        rec["open_review_status"] = (
            "confirmed" if slug in or_confirmed else ("flagged" if slug in or_flagged else ("known" if slug in or_known else "unreviewed"))
        )
        rec["community_review_status"] = (
            "checked" if slug in cr_checked else ("flagged" if slug in cr_flagged else ("known" if slug in cr_known else "unreviewed"))
        )
        wp = wiki_dir / f"{slug}.json"
        if wp.exists():
            raw = wp.read_bytes()
            wd = json.loads(raw.decode("utf-8"))
            rec["wiki_snapshot_sha256"] = sha256_bytes(raw)
            rec["wiki_progress"] = wd.get("progress")
            rec["wiki_total_decls"] = wd.get("totalDecls")
            # Write clean summary evidence record (not verbatim large third-party files)
            ev = {
                "erratum_id": spec["id"],
                "slug": slug,
                "upstream_commit": head_sha,
                "wiki_api_url": f"https://wiki.lefttosolve.com/api/problem/{slug}?limit=20",
                "wiki_snapshot_sha256": rec["wiki_snapshot_sha256"],
                "wiki_progress": wd.get("progress"),
                "wiki_problem_title": (wd.get("problem") or {}).get("title"),
                "statements_sha256": rec["statements_sha256"],
                "statements_lines": rec["statements_lines"],
                "proofs_sha256": rec["proofs_sha256"],
                "proofs_lines": rec["proofs_lines"],
                "open_review_status": rec["open_review_status"],
                "community_review_status": rec["community_review_status"],
            }
            (evidence_dir / f"{spec['id'].lower()}_{slug}.json").write_bytes(
                (json.dumps(ev, indent=2, sort_keys=True) + "\n").encode("utf-8")
            )
        errata_records.append(rec)

    # E7 contamination records
    e7_items = []
    for slug in CONTAMINATION_SLUGS:
        wp = wiki_dir / f"{slug}.json"
        raw = wp.read_bytes() if wp.exists() else b"{}"
        wd = json.loads(raw.decode("utf-8"))
        item = {
            "slug": slug,
            "open_review_status": (
                "confirmed" if slug in or_confirmed else ("flagged" if slug in or_flagged else ("known" if slug in or_known else "unreviewed"))
            ),
            "community_review_status": (
                "checked" if slug in cr_checked else ("flagged" if slug in cr_flagged else ("known" if slug in cr_known else "unreviewed"))
            ),
            "wiki_snapshot_sha256": sha256_bytes(raw) if wp.exists() else None,
            "wiki_progress": wd.get("progress"),
        }
        e7_items.append(item)
    (evidence_dir / "e7_wiki_contamination.json").write_bytes(
        (json.dumps({"erratum_id": "E7", "upstream_commit": head_sha, "items": e7_items}, indent=2, sort_keys=True) + "\n").encode("utf-8")
    )

    (REPO_ROOT / "data" / "lts_corpus_census.json").write_bytes(
        (json.dumps(census, indent=2, sort_keys=True) + "\n").encode("utf-8")
    )
    (REPO_ROOT / "data" / "errata_e1_e7_manifest.json").write_bytes(
        (
            json.dumps(
                {
                    "upstream_commit": head_sha,
                    "upstream_commit_date": head_date,
                    "errata": errata_records,
                    "e7_contamination": e7_items,
                },
                indent=2,
                sort_keys=True,
            )
            + "\n"
        ).encode("utf-8")
    )

    # Build data/MANIFEST.sha256 (sorted, deterministic, relative POSIX paths)
    data_root = REPO_ROOT / "data"
    manifest_lines = []
    for p in sorted(data_root.rglob("*")):
        if p.is_file() and p.name != "MANIFEST.sha256":
            rel = p.relative_to(data_root).as_posix()
            manifest_lines.append(f"{sha256_bytes(p.read_bytes())}  {rel}")
    (data_root / "MANIFEST.sha256").write_bytes(("\n".join(manifest_lines) + "\n").encode("utf-8"))

    print(f"Extracted census & E1-E7 evidence from HEAD {head_sha[:12]}")
    print(f"  proofs_total={len(proofs_all)} (direct={len(proofs_direct)}, steps={len(proofs_steps)})")
    print(f"  statements={len(statements_all)}, reductions={len(reductions_all)}")
    print(f"  open_review={census['open_review']['total']} (flagged={len(or_flagged)}, flagged_on_main={len(flagged_with_proof_or_red)})")
    print(f"  contradictions={contradictions}")
    print(f"  wp_direct={len(wp_direct)} (unreviewed={wp_breakdown['unreviewed']})")
    print(f"  data/MANIFEST.sha256 entries={len(manifest_lines)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
