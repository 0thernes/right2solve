#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate deterministic LF-only data/MANIFEST.sha256 and root CHECKSUMS.sha256
over all tracked deliverables, then attempt a live RFC 3161 TSA timestamp
(CHECKSUMS.sha256.tsr) via DigiCert or FreeTSA, recording exact outcome honestly
in results/tsa_receipt.json (which is excluded from CHECKSUMS.sha256 to prevent
circular self-hash invalidation).
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import urllib.error
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent

SKIP_DIRS = {".git", ".lake", "target", "build", "__pycache__", ".pytest_cache", ".ruff_cache", ".mypy_cache"}
SKIP_FILES = {"CHECKSUMS.sha256", "CHECKSUMS.sha256.tsr", "CHECKSUMS.sha256.tsq", "tsa_receipt.json"}


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_tsq_der(sha256_digest: bytes) -> bytes:
    """Build a minimal valid RFC 3161 TimeStampReq DER (SHA-256 OID 2.16.840.1.101.3.4.2.1, certReq=true)."""
    alg_id = b"\x30\x0d\x06\x09\x60\x86\x48\x01\x65\x03\x04\x02\x01\x05\x00"
    oct_hash = b"\x04\x20" + sha256_digest
    msg_imprint = b"\x30" + bytes([len(alg_id) + len(oct_hash)]) + alg_id + oct_hash
    version = b"\x02\x01\x01"
    cert_req = b"\x01\x01\xff"
    body = version + msg_imprint + cert_req
    return b"\x30" + bytes([len(body)]) + body


def request_rfc3161(checksums_path: pathlib.Path) -> dict:
    digest_bytes = hashlib.sha256(checksums_path.read_bytes()).digest()
    tsq = build_tsq_der(digest_bytes)
    tsr_path = ROOT / "CHECKSUMS.sha256.tsr"
    urls = [
        ("DigiCert", "http://timestamp.digicert.com"),
        ("FreeTSA", "https://freetsa.org/tsr"),
    ]
    errors = []
    for name, url in urls:
        try:
            req = urllib.request.Request(
                url,
                data=tsq,
                headers={"Content-Type": "application/timestamp-query"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=15) as resp:
                data = resp.read()
                if resp.status == 200 and len(data) > 64 and data[0] == 0x30:
                    tsr_path.write_bytes(data)
                    return {
                        "tsa_obtained": True,
                        "provider": name,
                        "url": url,
                        "tsr_file": "CHECKSUMS.sha256.tsr",
                        "tsr_bytes": len(data),
                        "checksums_sha256": digest_bytes.hex(),
                        "tsr_sha256": hashlib.sha256(data).hexdigest(),
                    }
                errors.append(f"{name}: unexpected response status={resp.status} len={len(data)}")
        except (OSError, urllib.error.URLError, TimeoutError) as exc:
            errors.append(f"{name}: {exc}")
    return {
        "tsa_obtained": False,
        "checksums_sha256": digest_bytes.hex(),
        "errors": errors,
        "honest_note": "RFC 3161 TSA endpoints unreachable from this session; CHECKSUMS.sha256 generated deterministically.",
    }


def main() -> int:
    # 1. Write data/MANIFEST.sha256 FIRST so CHECKSUMS.sha256 includes its final hash cleanly.
    data_dir = ROOT / "data"
    data_entries: list[str] = []
    for p in sorted(data_dir.rglob("*")):
        if not p.is_file() or p.name == "MANIFEST.sha256":
            continue
        rel = p.relative_to(ROOT).as_posix()
        data_entries.append(f"{sha256_file(p)}  {rel}")
    data_manifest = data_dir / "MANIFEST.sha256"
    data_manifest.write_text("\n".join(data_entries) + "\n", encoding="utf-8", newline="\n")

    # 2. Write root CHECKSUMS.sha256 (LF-only, excluding self/TSR/tsa_receipt.json)
    entries: list[str] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in SKIP_DIRS for part in p.parts):
            continue
        if p.name in SKIP_FILES:
            continue
        if p.parent.name == "paper" and p.suffix in {".aux", ".bbl", ".blg", ".log", ".out", ".pdf", ".xdv", ".fls", ".fdb_latexmk"}:
            continue
        rel = p.relative_to(ROOT).as_posix()
        entries.append(f"{sha256_file(p)}  {rel}")

    checksums_path = ROOT / "CHECKSUMS.sha256"
    checksums_path.write_text("\n".join(entries) + "\n", encoding="utf-8", newline="\n")

    # 3. Attempt live RFC 3161 timestamp over CHECKSUMS.sha256
    tsa_info = request_rfc3161(checksums_path)
    (ROOT / "results" / "tsa_receipt.json").write_text(
        json.dumps(tsa_info, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(
        f"Wrote {len(data_entries)} entries to data/MANIFEST.sha256 and {len(entries)} LF-only entries to CHECKSUMS.sha256 | "
        f"RFC3161 tsa_obtained={tsa_info['tsa_obtained']} ({tsa_info.get('provider', 'offline')})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
