#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live-verify all DOIs in paper/refs.bib against Crossref API."""

from __future__ import annotations

import json
import sys
import urllib.parse
import urllib.request
from pathlib import Path

DOIS = [
    "10.1103/PhysRevA.69.052330",
    "10.1103/PhysRevA.86.052335",
    "10.1103/PhysRevA.55.900",
    "10.1103/PhysRevLett.118.200502",
    "10.1103/PhysRevLett.128.080507",
    "10.1088/1751-8121/aaade5",
    "10.1007/978-3-030-79876-5_37",
    "10.1145/3372885.3373824",
    "10.1109/18.796376",
    "10.1007/jhep06(2015)149",
    "10.1103/prxquantum.3.010101",
]

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "crossref_verified_citations.json"


def fetch(doi: str) -> dict:
    url = "https://api.crossref.org/works/" + urllib.parse.quote(doi, safe="")
    req = urllib.request.Request(
        url, headers={"User-Agent": "SovereignAudit/1.0 (mailto:0_0@0thernes.art)"}
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        m = json.loads(resp.read().decode("utf-8"))["message"]
    authors = [
        f"{a.get('family', '')}, {a.get('given', '')}".strip(", ")
        for a in m.get("author", [])
    ]
    date_parts = (
        m.get("published-print", {}).get("date-parts")
        or m.get("published-online", {}).get("date-parts")
        or m.get("published", {}).get("date-parts")
        or [[None]]
    )
    return {
        "doi": doi,
        "title": m["title"][0],
        "authors": authors,
        "year": date_parts[0][0],
        "journal": (m.get("container-title") or [""])[0],
        "volume": m.get("volume", ""),
        "issue": m.get("issue", ""),
        "page": m.get("page", ""),
    }


def main() -> int:
    verified = {}
    failed = {}
    for d in DOIS:
        try:
            info = fetch(d)
            verified[d] = info
            print(f"[OK] {d} ({info['year']}): {info['title']}")
        except Exception as exc:
            failed[d] = str(exc)
            print(f"[ERR] {d}: {exc}")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps({"verified": verified, "failed": failed}, indent=2) + "\n", encoding="utf-8")
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
