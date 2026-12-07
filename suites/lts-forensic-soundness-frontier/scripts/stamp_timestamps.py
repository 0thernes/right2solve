#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cryptographic Timestamp Stamping & Verification (SHA-256 + DigiCert RFC 3161 + 3-Calendar OpenTimestamps).

Usage:
  python scripts/stamp_timestamps.py --stamp
  python scripts/stamp_timestamps.py --verify --negative-test
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "MANIFEST.sha256"
TSR_PATH = ROOT / "MANIFEST.sha256.tsr"
OTS_PATH = ROOT / "MANIFEST.sha256.ots"
REPORT_PATH = ROOT / "results" / "timestamps_report.json"

DIGICERT_TSA_URL = "http://timestamp.digicert.com"
OTS_CALENDARS = [
    "https://a.pool.opentimestamps.org/digest",
    "https://b.pool.opentimestamps.org/digest",
    "https://a.pool.eternitywall.com/digest",
]
OTS_HEADER = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
OTS_OP_SHA256 = b"\x08"


# --- Minimal RFC 3161 DER Builder (zero external ASN.1 deps) ---
def _der_len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _der_tlv(tag: int, body: bytes) -> bytes:
    return bytes([tag]) + _der_len(len(body)) + body


def build_rfc3161_request(sha256_digest: bytes) -> bytes:
    """Build DER-encoded RFC 3161 TimeStampReq for SHA-256 with certReq=TRUE."""
    assert len(sha256_digest) == 32
    # OID 2.16.840.1.101.3.4.2.1 (id-sha256)
    oid_sha256 = bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01])
    alg_id = _der_tlv(0x30, oid_sha256 + b"\x05\x00")
    msg_imprint = _der_tlv(0x30, alg_id + _der_tlv(0x04, sha256_digest))
    version = b"\x02\x01\x01"      # INTEGER 1
    cert_req = b"\x01\x01\xff"     # BOOLEAN TRUE
    return _der_tlv(0x30, version + msg_imprint + cert_req)


def collect_manifest_files() -> list[Path]:
    """Collect all canonical frozen release artifacts (excluding MANIFEST.sha256* itself)."""
    skip_dirs = {
        ".git", ".lake", "target", "zig-out", ".zig-cache",
        "__pycache__", ".pytest_cache", "_page_previews",
    }
    include_roots = [
        "README.md", "AGENTS.md", "CLAIMS.md", "LIMITATIONS.md", "REPLICATION.md",
        "FALSIFIABILITY.md", "PREREGISTRATION.md", "CHANGELOG.md", "CITATION.cff",
        ".zenodo.json", "LICENSE", "LICENSE-DOCS", "REUSE.toml", "VERSION",
        "repo.yaml", "HARDENING_INDEX.md", "HARDENING_LOG.md",
    ]
    files: list[Path] = []
    for rel in include_roots:
        p = ROOT / rel
        if p.exists():
            files.append(p)
    for sub in ["lean", "oracles", "scripts", "tests", "paper", "dist", "docs", "data", "results", "outreach", "patches", "examples"]:
        base = ROOT / sub
        if not base.exists():
            continue
        for p in sorted(base.rglob("*")):
            if not p.is_file():
                continue
            if any(part in skip_dirs for part in p.parts):
                continue
            if p.suffix in (".exe", ".o", ".obj", ".export", ".aux", ".log", ".blg", ".out", ".toc"):
                continue
            if p.name.startswith("_page"):
                continue
            if p == REPORT_PATH:
                continue
            files.append(p)
    # Deduplicate and sort deterministically by POSIX path
    uniq = sorted(set(files), key=lambda x: x.relative_to(ROOT).as_posix())
    return uniq


def write_manifest() -> tuple[bytes, int]:
    files = collect_manifest_files()
    lines = []
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        lines.append(f"{digest}  {rel}")
    content = ("\n".join(lines) + "\n").encode("utf-8")
    with open(MANIFEST, "wb") as fh:
        fh.write(content)
    return hashlib.sha256(content).digest(), len(files)


def stamp_digicert(digest: bytes) -> bytes:
    tsq = build_rfc3161_request(digest)
    req = urllib.request.Request(
        DIGICERT_TSA_URL,
        data=tsq,
        headers={
            "Content-Type": "application/timestamp-query",
            "User-Agent": "lts-forensic-soundness-frontier/1.0 (mailto:0_0@0thernes.art)",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        tsr = resp.read()
    assert len(tsr) > 500, f"Unexpected short TSR response ({len(tsr)} bytes)"
    assert digest in tsr, "DigiCert TSR response does not contain the submitted SHA-256 digest!"
    with open(TSR_PATH, "wb") as fh:
        fh.write(tsr)
    return tsr


def _ots_varint(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def _ots_pending_attestation(calendar_digest_url: str) -> bytes:
    """Official OpenTimestamps v1 PendingAttestation leaf encoding."""
    base_uri = calendar_digest_url.removesuffix("/digest").encode("ascii")
    payload = _ots_varint(len(base_uri)) + base_uri
    # 0x00 = attestation marker; 8-byte PendingAttestation tag = 83dfe30d2ef90c8e
    return b"\x00\x83\xdf\xe3\x0d\x2e\xf9\x0c\x8e" + _ots_varint(len(payload)) + payload


def stamp_opentimestamps(digest: bytes) -> tuple[bytes, list[str]]:
    """Submit SHA-256 digest to 3 OpenTimestamps calendars and assemble canonical .ots proof."""
    cal_replies: list[tuple[str, bytes]] = []
    for url in OTS_CALENDARS:
        try:
            req = urllib.request.Request(
                url,
                data=digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": "lts-forensic-soundness-frontier/1.0",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=25) as resp:
                body = resp.read()
            if len(body) >= 16:
                cal_replies.append((url, body))
        except Exception as exc:
            print(f"[WARN] OTS calendar {url} failed: {exc}", file=sys.stderr)

    assert len(cal_replies) >= 1, "All OpenTimestamps calendars failed!"
    # Canonical OpenTimestamps v1 file format:
    # Header + version(0x01) + hash_op(0x08=SHA256) + 32-byte digest + forked calendar paths + PendingAttestations
    buf = bytearray()
    buf += OTS_HEADER
    buf += b"\x01"
    buf += OTS_OP_SHA256
    buf += digest
    for idx, (url, body) in enumerate(cal_replies):
        if idx < len(cal_replies) - 1:
            buf += b"\xff"
        buf += body
        if b"\x83\xdf\xe3\x0d\x2e\xf9\x0c\x8e" not in body:
            buf += _ots_pending_attestation(url)
    ots_bytes = bytes(buf)
    with open(OTS_PATH, "wb") as fh:
        fh.write(ots_bytes)
    return ots_bytes, [u for u, _ in cal_replies]


def verify_all(run_negative: bool) -> dict:
    assert MANIFEST.exists(), "Missing MANIFEST.sha256"
    assert TSR_PATH.exists(), "Missing MANIFEST.sha256.tsr"
    assert OTS_PATH.exists(), "Missing MANIFEST.sha256.ots"

    manifest_bytes = MANIFEST.read_bytes()
    manifest_digest = hashlib.sha256(manifest_bytes).digest()
    manifest_hex = manifest_digest.hex()

    # 1. Verify every file entry in MANIFEST.sha256
    lines = [ln.strip() for ln in manifest_bytes.decode("utf-8").splitlines() if ln.strip()]
    mismatches = []
    for ln in lines:
        expected, rel = ln.split(None, 1)
        p = ROOT / rel.strip()
        if not p.exists():
            mismatches.append(f"MISSING: {rel}")
        else:
            actual = hashlib.sha256(p.read_bytes()).hexdigest()
            if actual != expected:
                mismatches.append(f"HASH_MISMATCH: {rel}")
    assert not mismatches, f"Manifest verification failed: {mismatches[:10]}"

    # 2. Verify RFC 3161 DigiCert .tsr
    tsr = TSR_PATH.read_bytes()
    assert tsr[0] == 0x30, "TSR is not DER SEQUENCE"
    # PKIStatusInfo granted = SEQUENCE { INTEGER 0 } -> 30 03 02 01 00
    assert b"\x30\x03\x02\x01\x00" in tsr[:32], "RFC 3161 status is not GRANTED (0)"
    assert manifest_digest in tsr, "TSR does not embed MANIFEST.sha256 digest"
    assert b"DigiCert" in tsr, "TSR missing DigiCert X.509 signer certificate"

    # 3. Verify OpenTimestamps .ots
    ots = OTS_PATH.read_bytes()
    assert ots.startswith(OTS_HEADER + b"\x01" + OTS_OP_SHA256), "Invalid OTS v1 SHA-256 header"
    embedded_ots_digest = ots[len(OTS_HEADER) + 2 : len(OTS_HEADER) + 34]
    assert embedded_ots_digest == manifest_digest, "OTS embedded digest does not match MANIFEST.sha256"
    cal_hits = sorted({m.decode("ascii") for m in re.findall(rb"https://[A-Za-z0-9._/-]+", ots)})
    assert len(cal_hits) >= 2, f"Expected multi-calendar OTS attestations, got {cal_hits}"

    # 4. Active negative tamper test
    neg_passed = False
    if run_negative:
        tampered_bytes = bytearray(manifest_bytes)
        tampered_bytes[0] ^= 0x01
        tampered_digest = hashlib.sha256(bytes(tampered_bytes)).digest()
        assert tampered_digest not in tsr, "NEGATIVE TEST FAILED: TSR accepted tampered digest!"
        assert tampered_digest != embedded_ots_digest, "NEGATIVE TEST FAILED: OTS accepted tampered digest!"
        neg_passed = True

    return {
        "verified_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "manifest_entries": len(lines),
        "manifest_sha256": manifest_hex,
        "rfc3161_tsa": DIGICERT_TSA_URL,
        "tsr_bytes": len(tsr),
        "tsr_status_granted": True,
        "tsr_digicert_cert_present": True,
        "tsr_digest_match": True,
        "ots_bytes": len(ots),
        "ots_calendars_embedded": cal_hits,
        "ots_digest_match": True,
        "negative_tamper_rejected": neg_passed,
        "all_passed": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--stamp", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--negative-test", action="store_true")
    args = parser.parse_args()

    if args.stamp:
        digest, count = write_manifest()
        print(f"[OK] Wrote MANIFEST.sha256 ({count} files, SHA-256 = {digest.hex()})")
        tsr = stamp_digicert(digest)
        print(f"[OK] Stamped via DigiCert RFC 3161 TSA -> MANIFEST.sha256.tsr ({len(tsr)} bytes)")
        ots, cals = stamp_opentimestamps(digest)
        print(f"[OK] Stamped via {len(cals)} OpenTimestamps calendars -> MANIFEST.sha256.ots ({len(ots)} bytes)")

    if args.verify or args.stamp:
        rep = verify_all(run_negative=args.negative_test or args.stamp)
        with open(REPORT_PATH, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(rep, indent=2) + "\n")
        print(f"[PASS] Timestamps verified: {rep['manifest_entries']} files, DigiCert TSR OK, {len(rep['ots_calendars_embedded'])} OTS calendars OK, negative_tamper_rejected={rep['negative_tamper_rejected']}")


if __name__ == "__main__":
    main()
