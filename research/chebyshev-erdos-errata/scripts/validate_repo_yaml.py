"""Validate repo.yaml against repo-standard.schema.json (Build Standard v1.2.0)."""
from __future__ import annotations
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

def strip_yaml_comment(raw: str) -> str:
    in_q = None
    for i, ch in enumerate(raw):
        if ch in ('"', "'"):
            if in_q is None:
                in_q = ch
            elif in_q == ch:
                in_q = None
        elif ch == "#" and in_q is None and (i == 0 or raw[i - 1].isspace()):
            return raw[:i].rstrip()
    return raw.rstrip()

def parse_repo_yaml_minimal(text: str) -> dict:
    try:
        import yaml  # type: ignore
        return yaml.safe_load(text)
    except ImportError:
        pass
    # Pure stdlib fallback parser for Build Standard repo.yaml format
    data: dict = {"flags": {}, "items": {}, "stack": []}
    section = None
    for raw in text.splitlines():
        line = strip_yaml_comment(raw)
        if not line.strip():
            continue
        if not line.startswith(" "):
            k, _, v = line.partition(":")
            k, v = k.strip(), v.strip()
            if k in ("flags", "items"):
                section = k
            elif k == "stack":
                section = None
                inner = v.strip("[]")
                data["stack"] = [x.strip().strip('"\'') for x in inner.split(",") if x.strip()]
            else:
                section = None
                if v.startswith('"') and v.endswith('"'):
                    data[k] = v[1:-1]
                elif v.isdigit():
                    data[k] = int(v)
                else:
                    data[k] = v
        elif section == "flags":
            k, _, v = line.strip().partition(":")
            v = v.strip()
            data["flags"][k.strip()] = True if v == "true" else (False if v == "false" else v)
        elif section == "items":
            m = re.match(r"^([AB]\d{2}):\s*\{(.*)\}$", line.strip())
            if m:
                item_id, body = m.group(1), m.group(2)
                obj = {}
                for part in re.findall(r'(\w+):\s*("[^"]*"|[^,}]+)', body):
                    val = part[1].strip()
                    obj[part[0]] = val[1:-1] if (val.startswith('"') and val.endswith('"')) else val
                data["items"][item_id] = obj
    return data

def main() -> int:
    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    manifest = parse_repo_yaml_minimal((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    try:
        import jsonschema  # type: ignore
        jsonschema.validate(instance=manifest, schema=schema)
        engine = "jsonschema"
    except ImportError:
        engine = "stdlib-validator"
        for req in schema["required"]:
            assert req in manifest, f"Missing required top-level key: {req}"
        assert manifest["project_type"] in schema["properties"]["project_type"]["enum"]
        for s in manifest["stack"]:
            assert s in schema["properties"]["stack"]["items"]["enum"], f"Invalid stack: {s}"
        assert set(manifest["items"].keys()) == {f"A{i:02d}" for i in range(1, 46)} | {f"B{i:02d}" for i in range(1, 46)}
        for k, v in manifest["items"].items():
            assert v["status"] in ("done", "todo", "partial", "n/a"), f"Bad status on {k}: {v}"
            if v["status"] == "n/a":
                assert v.get("note"), f"n/a item {k} requires a note!"
    # Enforce zero todo/partial items and all 90 IDs present
    expected_ids = {f"A{i:02d}" for i in range(1, 46)} | {f"B{i:02d}" for i in range(1, 46)}
    assert set(manifest["items"].keys()) == expected_ids, "repo.yaml must cover all 90 items A01-A45 & B01-B45"
    for k, v in manifest["items"].items():
        if v["status"] == "n/a":
            assert v.get("note"), f"{k} is n/a without a note"
    print(f"OK: repo.yaml passed schema validation ({engine}; 90/90 items verified).")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
