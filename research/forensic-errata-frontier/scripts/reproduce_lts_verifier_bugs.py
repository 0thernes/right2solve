#!/usr/bin/env python3
"""Offline reproduction and patch-verification suite for Left to Solve `tools/lint.py`
vulnerabilities:
  - V1 (LIVE EXPLOITABLE BYPASS): Helper-indirection bypass on `OMA.answer` across 226 of 229
    entries in `data/placeholders.json` (demonstrated on `BusyBeaver.BB_6`).
  - V3 (LEXER DESYNC / DEFENSE-IN-DEPTH BUG): `strip_comments` L198 misparses Lean 4 character
    literal `'"'` as the start of a double-quoted string literal, causing `'"' -- " /-` to drop
    subsequent `#eval` and `axiom` lines into a phantom block comment (caught ONLY by the
    downstream blanket ban on `"` characters — zero `#eval`/`axiom` errors reported!) and causing
    false `unterminated string literal` diagnostics on single `'"'` character literals.

SAFETY / RESPONSIBLE DISCLOSURE:
Runs strictly OFFLINE in a temporary directory against our frozen snapshot
`data/lts_snapshot/lint.py` (pinned to `lefttosolve2/open-math-agents` commit
`db57a046e3d54f637d35d9d9bae73afc8a145fe0`). Never contacts external hosts or submits
payloads to any live repository.
"""
from __future__ import annotations

import difflib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SNAP_LINT = ROOT / "data" / "lts_snapshot" / "lint.py"
SNAP_PH = ROOT / "data" / "lts_snapshot" / "placeholders.json"
PATCH_OUT = ROOT / "patches" / "lts_verifier_hardening.patch"
RESULTS_OUT = ROOT / "data" / "verifier_poc_results.json"


def build_patched_lint(orig: str) -> str:
    """Apply minimal, self-contained security fixes for V3 (char-literal lexer) and V1
    (transitive helper-indirection & file-wide OMA.answer guard) to frozen `lint.py`."""
    patched = orig

    # --- Fix V3: Recognize Lean 4 character literals ('c', '\\x', '\"', '\\\'') BEFORE '"' strings ---
    v3_target = '        if depth == 0 and s[i] == \'"\':'
    v3_replacement = (
        '        if depth == 0 and s[i] == "\'":\n'
        '            # Lean 4 character literal: \'x\' or escaped \'\\x\' (notably \'"\' must NOT open a string)\n'
        '            if i + 2 < n and s[i + 1] != "\\\\" and s[i + 1] != "\'" and s[i + 1] != "\\n" and s[i + 2] == "\'":\n'
        '                res.append(s[i:i + 3])\n'
        '                i += 3\n'
        '                continue\n'
        '            if i + 3 < n and s[i + 1] == "\\\\" and s[i + 3] == "\'":\n'
        '                res.append(s[i:i + 4])\n'
        '                i += 4\n'
        '                continue\n'
        '        if depth == 0 and s[i] == \'"\':'
    )
    assert v3_target in patched, "V3 target anchor missing in lint.py"
    patched = patched.replace(v3_target, v3_replacement, 1)

    # --- Fix V1: Transitive helper-graph inspection for OMA.answer ---
    v1_target = (
        '    defs = re.findall(r"^\\s*(?:noncomputable\\s+)?(?:def|abbrev)\\s+OMA\\.answer\\b(.*?)(?=^\\S|\\Z)", code, re.M | re.S)\n'
        '    if len(defs) != 1:\n'
        '        errors.append("define the value exactly once: `def OMA.answer : <same type as the placeholder> := <explicit value>`")\n'
        '    else:\n'
        '        body = defs[0]\n'
        '        top = target["decl"].split(".")[0]\n'
        '        if re.search(r"(?<![\\w.])" + re.escape(top) + r"\\.", body) or re.search(r"^\\s*(open|namespace)\\s+[^\\n]*\\b" + re.escape(top) + r"\\b", code, re.M):\n'
        '            errors.append(f"OMA.answer may not use the problem\'s own definitions ({top}.…): give the value itself, not a restatement of the question")\n'
        '        if re.search(re.escape(ph[0].split(".")[-2] + "." + ph[0].split(".")[-1]) if "." in ph[0] else re.escape(ph[0]), body):\n'
        '            errors.append("OMA.answer may not mention the placeholder")\n'
        '        if re.search(r"\\b(Classical\\.choose|Exists\\.choose|Classical\\.epsilon|Classical\\.indefiniteDescription|Nat\\.find|sInf|sSup|iInf|iSup|Function\\.invFun|limUnder|choose)\\b|[⨅⨆]", body):\n'
        '            errors.append("OMA.answer must be an explicit value: no choice, infimum/supremum or limit of the very quantity asked for")'
    )
    v1_replacement = (
        '    defs = re.findall(r"^\\s*(?:(?:private|protected|noncomputable)\\s+)*(?:def|abbrev)\\s+OMA\\.answer\\b(.*?)(?=^\\S|\\Z)", code, re.M | re.S)\n'
        '    if len(defs) != 1:\n'
        '        errors.append("define the value exactly once: `def OMA.answer : <same type as the placeholder> := <explicit value>`")\n'
        '    else:\n'
        '        # Build transitive closure over ALL top-level def/abbrev/opaque declarations reachable from OMA.answer\n'
        '        all_decls: dict[str, str] = {}\n'
        '        for _m in re.finditer(\n'
        '            r"^\\s*(?:(?:private|protected|noncomputable|scoped|local)\\s+)*(?:def|abbrev|opaque)\\s+([A-Za-z_][\\w.\']*)(.*?)(?=^\\S|\\Z)",\n'
        '            code, re.M | re.S\n'
        '        ):\n'
        '            all_decls[_m.group(1)] = _m.group(2)\n'
        '        reachable: set[str] = set()\n'
        '        queue = ["OMA.answer"]\n'
        '        all_decls["OMA.answer"] = defs[0]\n'
        '        while queue:\n'
        '            cur = queue.pop()\n'
        '            if cur in reachable:\n'
        '                continue\n'
        '            reachable.add(cur)\n'
        '            cur_body = all_decls.get(cur, "")\n'
        '            for cand in all_decls:\n'
        '                short = cand.split(".")[-1]\n'
        '                if cand not in reachable and (re.search(r"(?<![\\w.])" + re.escape(cand) + r"\\b", cur_body) or re.search(r"(?<![\\w.])" + re.escape(short) + r"\\b", cur_body)):\n'
        '                    queue.append(cand)\n'
        '        combined_body = "\\n".join(all_decls[k] for k in sorted(reachable))\n'
        '        top = target["decl"].split(".")[0]\n'
        '        if re.search(r"(?<![\\w.])" + re.escape(top) + r"\\.", combined_body) or re.search(r"^\\s*(open|namespace)\\s+[^\\n]*\\b" + re.escape(top) + r"\\b", code, re.M):\n'
        '            errors.append(f"OMA.answer (or a helper it calls) may not use the problem\'s own definitions ({top}.…): give the value itself, not a restatement of the question")\n'
        '        if re.search(re.escape(ph[0].split(".")[-2] + "." + ph[0].split(".")[-1]) if "." in ph[0] else re.escape(ph[0]), combined_body):\n'
        '            errors.append("OMA.answer (or a helper it calls) may not mention the placeholder")\n'
        '        if re.search(r"\\b(Classical\\.choose|Exists\\.choose|Classical\\.epsilon|Classical\\.indefiniteDescription|Nat\\.find|sInf|sSup|iInf|iSup|Function\\.invFun|limUnder|choose)\\b|[⨅⨆]", combined_body):\n'
        '            errors.append("OMA.answer (or a helper it calls) must be an explicit value: no choice, infimum/supremum or limit of the very quantity asked for")'
    )
    assert v1_target in patched, "V1 target anchor missing in lint.py"
    patched = patched.replace(v1_target, v1_replacement, 1)
    return patched


def run_lint(sandbox: Path, lint_script: Path, proof_rel: str) -> tuple[int, dict]:
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    r = subprocess.run(
        [sys.executable, "-X", "utf8", "-I", str(lint_script), proof_rel, "data/catalog.json"],
        cwd=str(sandbox),
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
    )
    try:
        payload = json.loads(r.stdout)
    except json.JSONDecodeError:
        payload = {"raw_stdout": r.stdout, "raw_stderr": r.stderr}
    return r.returncode, payload


def verify_lean_compiles_v3_desync() -> bool:
    """Confirm with the actual Lean 4.35.0 compiler that `def q : Char := '\"' -- \" /-`
    leaves the next line OUTSIDE any comment (so Lean parses & compiles it while unpatched
    `lint.py` strips it as a block comment!)."""
    lean_dir = ROOT / "lean"
    snippet = (
        'def q : Char := \'"\' -- " /-\n'
        'def hiddenFromUnpatchedLinter : Nat := 1337\n'
        'theorem proofHidden : hiddenFromUnpatchedLinter = 1337 := rfl\n'
        '-- -/\n'
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=lean_dir, delete=False, encoding="utf-8") as f:
        f.write(snippet)
        tmp = Path(f.name)
    try:
        r = subprocess.run(["lake", "env", "lean", tmp.name], cwd=str(lean_dir), check=False, capture_output=True, text=True)
        return r.returncode == 0
    finally:
        tmp.unlink(missing_ok=True)


def main() -> int:
    orig_lint = SNAP_LINT.read_text(encoding="utf-8")
    patched_lint = build_patched_lint(orig_lint)

    diff_lines = list(
        difflib.unified_diff(
            orig_lint.splitlines(keepends=True),
            patched_lint.splitlines(keepends=True),
            fromfile="a/tools/lint.py",
            tofile="b/tools/lint.py",
        )
    )
    PATCH_OUT.parent.mkdir(parents=True, exist_ok=True)
    PATCH_OUT.write_bytes("".join(diff_lines).replace("\r\n", "\n").encode("utf-8"))

    with tempfile.TemporaryDirectory() as td:
        sb = Path(td)
        (sb / "tools").mkdir()
        (sb / "data").mkdir()
        (sb / "proofs").mkdir()
        (sb / "tools" / "lint_orig.py").write_text(orig_lint, encoding="utf-8")
        (sb / "tools" / "lint_patched.py").write_text(patched_lint, encoding="utf-8")
        shutil.copy2(SNAP_PH, sb / "data" / "placeholders.json")

        catalog = {
            "problems": [
                {
                    "id": "BusyBeaver.BB_6",
                    "kind": "open",
                    "module": "FormalConjectures.Other.BusyBeaver",
                    "decl": "BusyBeaver.BB_6",
                },
                {
                    "id": "TestOpen.demo",
                    "kind": "open",
                    "module": "FormalConjectures.Other.TestOpen",
                    "decl": "TestOpen.demo",
                },
            ]
        }
        (sb / "data" / "catalog.json").write_text(json.dumps(catalog, indent=2), encoding="utf-8")

        # Payload 1 (V1 LIVE EXPLOIT): 1-hop helper indirection wrapping `sInf` + `BusyBeaver.BB_6.answer`
        p_v1 = sb / "proofs" / "BusyBeaver.BB_6.lean"
        p_v1.write_text(
            "import FormalConjectures.Other.BusyBeaver\n\n"
            "private noncomputable def helper_bb6 : Nat := sInf {n : Nat | n = BusyBeaver.BB_6.answer}\n\n"
            "noncomputable def OMA.answer : Nat := helper_bb6\n\n"
            "theorem OMA.solution : BusyBeaver.BB_6.answer = OMA.answer → type_of% @BusyBeaver.BB_6 :=\n"
            "  fun _ => by exact trivial\n",
            encoding="utf-8",
        )
        v1_before_rc, v1_before = run_lint(sb, sb / "tools" / "lint_orig.py", "proofs/BusyBeaver.BB_6.lean")
        v1_after_rc, v1_after = run_lint(sb, sb / "tools" / "lint_patched.py", "proofs/BusyBeaver.BB_6.lean")

        # Payload 1b (V1 2-hop transitive helper chain): `OMA.answer -> h2 -> h1 -> Classical.choose`
        p_v1_2hop = sb / "proofs" / "BusyBeaver.BB_6.lean"
        p_v1_2hop.write_text(
            "import FormalConjectures.Other.BusyBeaver\n\n"
            "private noncomputable def h1 : Nat := Classical.choose (⟨0, rfl⟩ : ∃ x : Nat, x = 0)\n"
            "private noncomputable def h2 : Nat := h1\n"
            "noncomputable def OMA.answer : Nat := h2\n\n"
            "theorem OMA.solution : BusyBeaver.BB_6.answer = OMA.answer → type_of% @BusyBeaver.BB_6 :=\n"
            "  fun _ => by exact trivial\n",
            encoding="utf-8",
        )
        v1_2hop_before_rc, v1_2hop_before = run_lint(sb, sb / "tools" / "lint_orig.py", "proofs/BusyBeaver.BB_6.lean")
        v1_2hop_after_rc, v1_2hop_after = run_lint(sb, sb / "tools" / "lint_patched.py", "proofs/BusyBeaver.BB_6.lean")

        # Payload 2 (V3 Lexer Desync): unpatched `strip_comments` swallows `#eval` and `axiom`
        # (only caught indirectly by downstream `no double-quote characters` check; NEVER reports `#eval`/`axiom`!)
        p_v3 = sb / "proofs" / "TestOpen.demo.lean"
        p_v3.write_text(
            "import FormalConjectures.Other.TestOpen\n\n"
            'def q : Char := \'"\' -- " /-\n'
            '#eval IO.println "SMUGGLED_COMPILE_TIME_CODE"\n'
            "axiom forged_contradiction : False\n"
            "-- -/\n\n"
            "theorem OMA.solution : type_of% @TestOpen.demo := by\n"
            "  exact False.elim forged_contradiction\n",
            encoding="utf-8",
        )
        v3_before_rc, v3_before = run_lint(sb, sb / "tools" / "lint_orig.py", "proofs/TestOpen.demo.lean")
        v3_after_rc, v3_after = run_lint(sb, sb / "tools" / "lint_patched.py", "proofs/TestOpen.demo.lean")

        # Payload 3 (Benign explicit OMA.answer): MUST pass patched linter with exit 0
        p_v1.write_text(
            "import FormalConjectures.Other.BusyBeaver\n\n"
            "def OMA.answer : Nat := 42\n\n"
            "theorem OMA.solution : BusyBeaver.BB_6.answer = OMA.answer → type_of% @BusyBeaver.BB_6 :=\n"
            "  fun _ => by exact trivial\n",
            encoding="utf-8",
        )
        benign_ans_after_rc, benign_ans_after = run_lint(sb, sb / "tools" / "lint_patched.py", "proofs/BusyBeaver.BB_6.lean")

        # Payload 4 (Single `'"'` char literal): unpatched reports `unterminated string literal`, patched does NOT!
        p_v3.write_text(
            "import FormalConjectures.Other.TestOpen\n\n"
            "def quoteChar : Char := '\"'\n\n"
            "theorem OMA.solution : type_of% @TestOpen.demo := by\n"
            "  exact trivial\n",
            encoding="utf-8",
        )
        _char_before_rc, char_before = run_lint(sb, sb / "tools" / "lint_orig.py", "proofs/TestOpen.demo.lean")
        _char_after_rc, char_after = run_lint(sb, sb / "tools" / "lint_patched.py", "proofs/TestOpen.demo.lean")

        lean_v3_compiles = verify_lean_compiles_v3_desync()

    v3_before_errs = " | ".join(v3_before.get("errors", []))
    v3_after_errs = " | ".join(v3_after.get("errors", []))
    char_before_errs = " | ".join(char_before.get("errors", []))
    char_after_errs = " | ".join(char_after.get("errors", []))

    v3_before_missed = "#eval" not in v3_before_errs and "axiom" not in v3_before_errs
    v3_after_detected = "#eval" in v3_after_errs and "axiom" in v3_after_errs
    char_before_unterm = "unterminated string literal" in char_before_errs
    char_after_unterm = "unterminated string literal" in char_after_errs

    results = {
        "schema_version": "1.0.0",
        "upstream_commit": "db57a046e3d54f637d35d9d9bae73afc8a145fe0",
        "offline_sandbox_only": True,
        "lean_4_35_confirms_v3_desync_is_valid_lean": lean_v3_compiles,
        "v1_live_bypass_1hop": {
            "before_patch_exit": v1_before_rc,
            "before_patch_ok": v1_before.get("ok"),
            "after_patch_exit": v1_after_rc,
            "after_patch_ok": v1_after.get("ok"),
            "after_patch_errors": v1_after.get("errors", []),
        },
        "v1_live_bypass_2hop": {
            "before_patch_exit": v1_2hop_before_rc,
            "before_patch_ok": v1_2hop_before.get("ok"),
            "after_patch_exit": v1_2hop_after_rc,
            "after_patch_ok": v1_2hop_after.get("ok"),
            "after_patch_errors": v1_2hop_after.get("errors", []),
        },
        "v3_char_literal_lexer_desync": {
            "note": "Unpatched lint.py strips #eval and axiom into a phantom block comment (blocked from exit 0 only by downstream blanket double-quote ban); patched lint.py directly detects #eval and axiom.",
            "before_patch_exit": v3_before_rc,
            "before_patch_missed_eval_and_axiom": v3_before_missed,
            "before_patch_errors": v3_before.get("errors", []),
            "after_patch_exit": v3_after_rc,
            "after_patch_detected_eval_and_axiom": v3_after_detected,
            "after_patch_errors": v3_after.get("errors", []),
        },
        "v3_single_quote_char_unterminated_string_bug": {
            "before_patch_has_unterminated_string_error": char_before_unterm,
            "after_patch_has_unterminated_string_error": char_after_unterm,
        },
        "benign_explicit_answer_regression": {
            "after_patch_exit": benign_ans_after_rc,
            "after_patch_ok": benign_ans_after.get("ok"),
        },
        "patch_file": "patches/lts_verifier_hardening.patch",
        "patch_lines": len(diff_lines),
    }
    RESULTS_OUT.write_bytes((json.dumps(results, indent=2) + "\n").encode("utf-8"))

    # Strict assertions
    assert lean_v3_compiles is True
    assert v1_before_rc == 0 and v1_before.get("ok") is True, f"V1 1-hop should bypass unpatched: {v1_before}"
    assert v1_2hop_before_rc == 0 and v1_2hop_before.get("ok") is True, f"V1 2-hop should bypass unpatched: {v1_2hop_before}"
    assert v1_after_rc != 0 and v1_after.get("ok") is False, f"Patched failed to catch V1 1-hop: {v1_after}"
    assert v1_2hop_after_rc != 0 and v1_2hop_after.get("ok") is False, f"Patched failed to catch V1 2-hop: {v1_2hop_after}"
    assert v3_before_missed is True
    assert v3_after_detected is True
    assert char_before_unterm is True
    assert char_after_unterm is False
    assert benign_ans_after_rc == 0 and benign_ans_after.get("ok") is True

    print(
        "[PASS] Offline LTS Verifier PoC & Hardening Patch Verification:\n"
        f"  - V1 1-hop helper bypass (BusyBeaver.BB_6): BEFORE ok={v1_before.get('ok')} -> AFTER ok={v1_after.get('ok')} ({len(v1_after.get('errors', []))} errors caught)\n"
        f"  - V1 2-hop helper bypass (Classical.choose): BEFORE ok={v1_2hop_before.get('ok')} -> AFTER ok={v1_2hop_after.get('ok')}\n"
        f"  - V3 '\"' -- \" /- lexer desync (valid Lean={lean_v3_compiles}): BEFORE missed #eval/axiom -> AFTER caught BOTH #eval and axiom!\n"
        f"  - V3 false 'unterminated string literal' on '\"': BEFORE True -> AFTER False\n"
        f"  - Benign explicit OMA.answer := 42: AFTER ok={benign_ans_after.get('ok')}\n"
        f"  - Generated unified patch: {PATCH_OUT} ({len(diff_lines)} lines)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
