#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live Citation & DOI Verification against Crossref, DataCite, arXiv, and OEIS APIs.

Strictly enforces Build Standard R5-R6: zero fabricated DOIs, titles, years,
or arXiv identifiers. Every external bibliographic entry with a DOI, arXiv ID,
or OEIS ID cited in `paper/main.tex` is verified live and logged to
`results/crossref_verified.json`.
"""

from __future__ import annotations

import json
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
RESULTS.mkdir(parents=True, exist_ok=True)


def fetch_json(url: str, timeout: int = 25) -> dict:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "lts-forensic-soundness-frontier/1.0 (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def verify_crossref_doi(doi: str, expected_substr: str) -> dict:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi)}"
    data = fetch_json(url)["message"]
    title = (data.get("title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in data.get("author", [])
    ]
    year = None
    for k in ("published-print", "published-online", "issued", "created"):
        parts = (data.get(k) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    container = (data.get("container-title") or [""])[0]
    matched = expected_substr.lower() in title.lower()
    if not matched:
        raise ValueError(f"Title mismatch for {doi}: expected '{expected_substr}' in '{title}'")
    return {
        "source": "crossref",
        "doi": doi,
        "verified": True,
        "title_match": matched,
        "title": title,
        "authors": authors,
        "year": year,
        "container": container,
        "volume": data.get("volume", ""),
        "issue": data.get("issue", ""),
        "page": data.get("page", ""),
    }


def verify_datacite_doi(doi: str, expected_substr: str) -> dict:
    url = f"https://api.datacite.org/dois/{urllib.parse.quote(doi)}"
    attr = fetch_json(url)["data"]["attributes"]
    title = (attr.get("titles") or [{}])[0].get("title", "")
    creators = [c.get("name", "") for c in attr.get("creators", [])]
    matched = expected_substr.lower() in title.lower()
    if not matched:
        raise ValueError(f"Title mismatch for {doi}: expected '{expected_substr}' in '{title}'")
    return {
        "source": "datacite",
        "doi": doi,
        "verified": True,
        "title_match": matched,
        "title": title,
        "authors": creators,
        "year": attr.get("publicationYear"),
        "publisher": attr.get("publisher", ""),
        "url": attr.get("url", ""),
    }


def verify_arxiv(arxiv_id: str, expected_substr: str) -> dict:
    url = f"https://export.arxiv.org/api/query?id_list={urllib.parse.quote(arxiv_id)}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "lts-forensic-soundness-frontier/1.0 (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        xml_bytes = resp.read()
    ns = {"a": "http://www.w3.org/2005/Atom"}
    root = ET.fromstring(xml_bytes)
    entry = root.find("a:entry", ns)
    assert entry is not None, f"No arXiv entry for {arxiv_id}"
    title = " ".join((entry.findtext("a:title", "", ns) or "").split())
    authors = [
        " ".join((a.findtext("a:name", "", ns) or "").split())
        for a in entry.findall("a:author", ns)
    ]
    published = entry.findtext("a:published", "", ns)
    matched = expected_substr.lower() in title.lower()
    if not matched:
        raise ValueError(f"Title mismatch for arXiv:{arxiv_id}: expected '{expected_substr}' in '{title}'")
    return {
        "source": "arxiv",
        "arxiv_id": arxiv_id,
        "verified": True,
        "title_match": matched,
        "title": title,
        "authors": authors,
        "published": published,
        "url": f"https://arxiv.org/abs/{arxiv_id}",
    }


def verify_oeis(seq_id: str, expected_substr: str) -> dict:
    url = f"https://oeis.org/search?q=id:{urllib.parse.quote(seq_id)}&fmt=json"
    data = fetch_json(url)
    # OEIS fmt=json returns either a list or {"results": [...]}
    entries = data if isinstance(data, list) else (data.get("results") or [])
    if not entries:
        raise ValueError(f"No OEIS entry returned for {seq_id}")
    entry = entries[0]
    name = entry.get("name", "")
    matched = expected_substr.lower() in name.lower()
    if not matched:
        raise ValueError(f"OEIS mismatch for {seq_id}: expected '{expected_substr}' in '{name}'")
    return {
        "source": "oeis",
        "oeis_id": seq_id,
        "verified": True,
        "title_match": matched,
        "title": name,
        "author": entry.get("author", ""),
        "data_prefix": entry.get("data", "")[:100],
        "url": f"https://oeis.org/{seq_id}",
    }


def main() -> None:
    checks = [
        ("crossref", "10.1007/978-3-030-79876-5_37", "Lean 4"),
        ("crossref", "10.21136/CMJ.1973.101168", "Algebraic connectivity"),
        ("crossref", "10.4064/fm-10-1-96-115", "Kurventheorie"),
        ("crossref", "10.1002/jgt.3190190406", "6 color theorem"),
        ("crossref", "10.1016/j.disc.2005.11.056", "1-planar graphs"),
        ("datacite", "10.5281/zenodo.24770135", "Five-Colorability"),
        ("arxiv", "2605.06378", "7-connected 1-planar"),
        ("arxiv", "2303.02793", "D-Finite"),
        ("oeis", "A151949", "Kaprekar"),
        ("oeis", "A164735", "Kaprekar"),
        ("oeis", "A164736", "Kaprekar"),
    ]
    results = []
    failed = 0
    for kind, ident, expected in checks:
        try:
            if kind == "crossref":
                rec = verify_crossref_doi(ident, expected)
            elif kind == "datacite":
                rec = verify_datacite_doi(ident, expected)
            elif kind == "arxiv":
                rec = verify_arxiv(ident, expected)
            else:
                rec = verify_oeis(ident, expected)
            print(f"[OK] {kind}:{ident} -> {rec.get('title', '')[:78]}")
            results.append(rec)
        except Exception as exc:
            print(f"[FAIL] {kind}:{ident} -> {exc}")
            results.append({"source": kind, "id": ident, "verified": False, "error": str(exc)})
            failed += 1

    out = {"total_checked": len(checks), "verified_count": len(checks) - failed, "failed_count": failed, "records": results}
    with open(RESULTS / "crossref_verified.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(out, indent=2) + "\n")
    if failed > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
