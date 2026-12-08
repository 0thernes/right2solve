# LTS compatibility lane

Drop-in Lean files for `lefttosolve2/open-math-agents` `tools/check.sh`.
The pin is `leanprover/lean4:v4.33.1` (`lean-toolchain` in this directory).

`tools/check.sh` copies `statements/` into the module library `OMAStatements`
and audits a submission whose theorem is the catalogue declaration. A disproof
has this shape:

```lean
import OMAStatements.S_<id_with_underscores>
theorem OMA.disproof : ¬ (type_of% @OMA.S_<id>.main) := ...
```

A reduction has this shape:

```lean
import OMAStatements.S_<id>
theorem main : H1 → H2 → type_of% @OMA.S_<id>.main := ...
```

## What is prepared

`scripts/build_findings.py` writes `proofs/` and `MANIFEST.json` from
`findings/registry.json`. A file is written only when the live statement's
function is the same one a machine-checked theorem in this repository already
computes, and the file names that statement's theorem.

Prepared files are not marked LTS-ready. Running them requires an
`open-math-agents` checkout and `OMA_FC` pointing at the formal-conjectures
commit in that repository's catalog, then:

```bash
tools/check.sh proofs/oeis-a357127.lean
```

with the prepared file copied to that checkout's `proofs/` path. This
repository does not vendor Mathlib or formal-conjectures, and CI here does
not execute that command.

## What is not prepared

Rows in [FINDINGS.md](../FINDINGS.md) with `prepare_drop_in` false stay out of
`proofs/`. The usual reason is that the machine-checked theorem uses a
zero-Mathlib encoding (integer block matrices, rational recurrences, private
topology, 1-jets) that is not the Mathlib type of `OMA.S_*.main`. Copying
those proofs in under the LTS theorem name would not be the same theorem.
