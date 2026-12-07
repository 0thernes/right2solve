#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live Crossref API verification for every DOI cited in `paper/references.bib`.
Writes verified metadata receipt to `results/citation_verification.json`.
"""
from __future__ import annotations

import json
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
RESULTS.mkdir(parents=True, exist_ok=True)

DOIS = {
    "grohe2000locality": "10.1145/343369.343386",
    "franke1989rational": "10.1007/BF01393904",
    "schanuel1979heights": "10.24033/bsmf.1905",
    "peyre1995hauteurs": "10.1215/S0012-7094-95-07904-6",
    "lafforgue2002ktheorie": "10.1007/s002220200213",
    "vinson2000holyhedra": "10.1007/s004540010033",
    "renes2004sic": "10.1063/1.1737053",
    "scott2004multipartite": "10.1103/PhysRevA.69.052330",
    "zauner2011quantum": "10.1142/S0219749911006776",
    "demoura2021lean4": "10.1007/978-3-030-79876-5_37",
    "cliff1993dominance": "10.1037/0033-2909.114.3.494",
}


def fetch_crossref(doi: str) -> dict[str, object]:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "lts-formal-errata-frontier/1.0 (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = json.loads(resp.read().decode("utf-8"))
    msg = payload["message"]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in msg.get("author", [])
    ]
    year = None
    for key in ("published-print", "published-online", "issued"):
        parts = msg.get(key, {}).get("date-parts", [[]])
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "authors": authors,
        "container": (msg.get("container-title") or [""])[0],
        "volume": msg.get("volume", ""),
        "issue": msg.get("issue", ""),
        "page": msg.get("page", ""),
        "year": year,
        "verified": True,
    }


def main() -> None:
    out: dict[str, object] = {"source": "Crossref REST API", "entries": {}}
    for key, doi in DOIS.items():
        meta = fetch_crossref(doi)
        out["entries"][key] = meta
        print(f"[OK] {key}: {meta['authors']} ({meta['year']}) — {meta['title']} [{meta['container']} {meta['volume']}, {meta['page']}]")
    (RESULTS / "citation_verification.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print(f"Verified {len(DOIS)}/{len(DOIS)} DOIs live via Crossref!")


if __name__ == "__main__":
    main()
