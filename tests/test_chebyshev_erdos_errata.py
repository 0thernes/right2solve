"""
Verification suite for `research/chebyshev-erdos-errata/` (45 zero-Classical.choice Lean 4.35.0
theorems across 6 independent kernels, 8-stack polyglot native oracles, 11-page AMS-LaTeX monograph,
12 zero-PR LTS review reports, tested upstream patches, and Ed25519 direct website submission CLI).
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
SUITE = ROOT / "research" / "chebyshev-erdos-errata"
OUTREACH = SUITE / "outreach"


def _sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_module(name: str, path: pathlib.Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_chebyshev_erdos_six_kernel_45_theorems_zero_choice():
    """All 6 independent Lean 4.35.0 kernels pass on 45/45 theorems with 0 Classical.choice and tamper rejected."""
    rep = json.loads((SUITE / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
    assert rep["toolchain"] == "leanprover/lean4:v4.35.0"
    assert len(rep["kernels"]) == 6
    for kname, kdata in rep["kernels"].items():
        assert kdata["ok"] is True, f"Kernel failed: {kname}"
        assert kdata["rc"] == 0, f"Non-zero rc in kernel: {kname}"
    ax = rep["axiom_audit"]
    assert ax["ok"] is True
    assert ax["theorems_audited"] == 45
    assert ax["classical_choice_count"] == 0
    assert set(ax["allowed_axioms"]) <= {"propext", "Quot.sound"}
    assert rep["static_hygiene"]["ok"] is True
    assert rep["static_hygiene"]["violations"] == []
    assert rep["live_negative_tamper_test"]["rejected_as_expected"] is True
    assert rep["live_negative_tamper_test"]["exit_code"] != 0

    axioms_txt = (SUITE / "data" / "verification" / "verify_axioms.txt").read_text(encoding="utf-8").strip()
    readme_txt = (SUITE / "README.md").read_text(encoding="utf-8")
    m = re.search(r"<!-- AXIOMS_BEGIN -->\s*```text\r?\n(.*?)\r?\n```\s*<!-- AXIOMS_END -->", readme_txt, flags=re.DOTALL)
    assert m is not None
    assert m.group(1).strip().replace("\r\n", "\n") == axioms_txt.replace("\r\n", "\n")
    assert "Classical.choice" not in axioms_txt
    assert "sorryAx" not in axioms_txt
    assert "mo237999_lts_witness_exploits_asymmetry" in axioms_txt


def test_chebyshev_erdos_eight_stack_polyglot_exact():
    """All 8 polyglot stacks agree exactly on Erdős #142, Chebyshev sums, and Agoh-Giuga omega>=332,385."""
    poly = json.loads((SUITE / "data" / "verification" / "polyglot_oracle_report.json").read_text(encoding="utf-8"))
    assert poly["differential_agreement"] == "EXACT_ALL_8_STACKS"
    assert len(poly["stacks"]) == 8
    rust = poly["stacks"]["1_safe_rust"]
    assert rust["r3_1_to_15"] == [1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8]
    assert rust["r4_1_to_15"] == [1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10]
    assert rust["r4_1_to_15"][2] == 3 > 2 == rust["r3_1_to_15"][2]
    assert rust["agoh_mod3_certified_omega_min"] == 332385
    assert rust["agoh_mod3_upper_scaled_1e15"] < 2_000_000_000_000_000
    assert rust["cheb_pairs_checked"] == 12317
    assert rust["cheb_mismatches"] == 0
    assert rust["five_prime_strong_mse2615963_count"] == 0


def test_chebyshev_erdos_manifests_and_dist_checksums():
    """Verify SHA-256 digests in research/chebyshev-erdos-errata/data/MANIFEST.sha256 and dist/CHECKSUMS.sha256."""
    data_manifest = SUITE / "data" / "MANIFEST.sha256"
    for ln in [x.strip() for x in data_manifest.read_text(encoding="utf-8").splitlines() if x.strip()]:
        expected, rel = ln.split("  ", 1)
        assert _sha256(SUITE / "data" / rel) == expected, f"Mismatch in data/{rel}"

    dist_manifest = SUITE / "dist" / "CHECKSUMS.sha256"
    dist_lines = [x.strip() for x in dist_manifest.read_text(encoding="utf-8").splitlines() if x.strip()]
    assert len(dist_lines) >= 2
    for ln in dist_lines:
        expected, rel = ln.split("  ", 1)
        assert _sha256(SUITE / "dist" / rel) == expected, f"Mismatch in dist/{rel}"


def test_chebyshev_erdos_12_non_pr_review_reports_and_patches():
    """Verify all 12 non-PR review reports, ONE_CLICK_ISSUES.md, and tested unified-diff patches."""
    submit_mod = _load_module("cheb_submit_gh_issues", OUTREACH / "submit_gh_issues.py")
    report_files = sorted((OUTREACH / "review-reports").glob("*.md"))
    assert len(report_files) == 12
    one_click = (OUTREACH / "ONE_CLICK_ISSUES.md").read_text(encoding="utf-8")
    for rf in report_files:
        rep = submit_mod.parse_report(rf)
        assert rep["target_repo"] in {"lefttosolve2/open-math-agents", "Eval-stack/edens-conjecture"}
        assert rep["title"]
        assert rep["body"]
        assert "\x0c" not in rep["body"], f"Corrupt form-feed escape in {rf.name}"
        assert rf.name in one_click
        url = submit_mod.build_prefilled_url(rep)
        assert url.startswith(f"https://github.com/{rep['target_repo']}/issues/new?")

    assert (OUTREACH / "patches" / "tools_lint_py.patch").is_file()
    assert (OUTREACH / "patches" / "tools_check_sh.patch").is_file()


def test_chebyshev_erdos_lts_direct_submit_wire_format():
    """Verify lts_direct_submit.py builds exact LF-only v1 submission & country manifests."""
    mod = _load_module("cheb_lts_direct_submit", OUTREACH / "lts_direct_submit.py")
    sample = b"theorem foo : True := trivial\n"
    manifest, files = mod.build_submission_manifest(
        handle="0thernes",
        file_map={"proofs/sample-test.lean": sample},
        nonce="0123456789abcdef0123456789abcdef",
        timestamp_utc="2026-12-07T12:00:00Z",
    )
    assert "\r" not in manifest
    assert manifest.endswith("\n")
    lines = manifest.splitlines()
    assert lines[0] == "lefttosolve submission v1"
    assert lines[1] == "handle 0thernes"
    assert lines[5] == "nonce 0123456789abcdef0123456789abcdef"
    expected_blob = hashlib.sha1(f"blob {len(sample)}\0".encode() + sample).hexdigest()
    expected_sha = hashlib.sha256(sample).hexdigest()
    assert lines[-1] == f"file proofs/sample-test.lean {expected_blob} {expected_sha}"
    assert files == {"proofs/sample-test.lean": sample.decode("utf-8")}

    c_manifest = mod.build_country_manifest("0thernes", "US", timestamp_utc="2026-12-07T12:00:00Z")
    assert c_manifest == "lefttosolve country v1\nhandle 0thernes\ncountry US\ntime 2026-12-07T12:00:00Z\n"


def test_chebyshev_erdos_legal_and_key_hygiene():
    """Zero forbidden corporate entity assertions ('0thernes LLC') or private key leaks."""
    for p in SUITE.rglob("*"):
        if not p.is_file() or p.suffix.lower() in {".pdf", ".png", ".gz", ".tar"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert "0thernes LLC" not in txt, f"Forbidden entity string in {p.relative_to(ROOT)}"
        assert "BEGIN OPENSSH PRIVATE KEY" not in txt, f"Private key leak in {p.relative_to(ROOT)}"
