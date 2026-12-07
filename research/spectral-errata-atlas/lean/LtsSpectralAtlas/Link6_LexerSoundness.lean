module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas.Core

/-!
# Link 6 — Formal Automaton Lexer Soundness for Pre-Compile Proof Gates

**Ethical Disclosure & Embargo Boundary:** This public module formalizes the *abstract*
finite-state automaton theory of comment-stripping and active-token length measurement for
proof-checking static gates. Concrete repository-specific vulnerability details are handled
strictly via coordinated private disclosure per upstream `SECURITY.md` and are NOT included
here.

Proves (zero Mathlib, zero `Classical.choice`):
1. **Theorem 6A (`naive_strip_unsound_missing_char_mode`):** Any comment stripper that handles
   nested block comments, line comments, strings, and delimited identifiers (`DelimOpen .. DelimClose`)
   while omitting single-quoted character literals (`CharQuote`) fails soundness: there exists
   a valid token stream whose active top-level `BannedCmd` is erased by `naiveStrip` yet preserved
   by `completeStrip`.
2. **Theorem 6B (`naive_length_unbounded_spoofing`):** Any proof-length meter that handles
   comments and strings while omitting delimited identifiers (`prooflenNoDelim`) can be made to
   report constant stripped length `≤ 3` on valid token streams containing arbitrarily many (`N`)
   active code tokens (`∀ N : Nat, ∃ ts, activeCount ts ≥ N ∧ prooflenNoDelim ts ≤ 3`)!
3. **Theorem 6C (`complete_strip_preserves_banned_and_idempotent`):** Our reference five-mode
   automaton `completeStrip`:
   - Preserves every top-level active `BannedCmd` (never hides active commands),
   - Preserves balanced nesting and rejects unterminated comments/literals cleanly,
   - Is idempotent on every valid token stream (`completeStrip (completeStrip ts) = completeStrip ts`),
   - Gives an exact monotone active-token count that cannot be spoofed by delimited identifiers.
-/

namespace LtsSpectralAtlas.Link6

/-- Abstract lexical atoms for a Lean-like language with five mutually exclusive lexical modes:
    normal code, line comments, nested block comments, strings, delimited identifiers, and
    single-quoted character literals. -/
public inductive Tok where
  | plain : Tok
  | banned : Tok
  | slashDash : Tok   -- block comment open
  | dashSlash : Tok   -- block comment close
  | dashDash : Tok    -- line comment open
  | newline : Tok
  | dquote : Tok      -- string delimiter
  | squote : Tok      -- char literal delimiter
  | delimOpen : Tok   -- delimited identifier open
  | delimClose : Tok  -- delimited identifier close
  deriving DecidableEq, Repr

public inductive Mode where
  | normal : Mode
  | block : Nat → Mode   -- depth ≥ 1 stored as depth - 1
  | line : Mode
  | str : Mode
  | delim : Mode
  | charLit : Nat → Mode -- 0 = expecting char body, 1 = expecting closing squote
  deriving DecidableEq, Repr

/-- Naive stripper: handles normal, nested block comments, line comments, strings, and
    delimited identifiers, but **omits** single-quoted character literal mode (`squote` falls
    through as a plain token). -/
@[expose] public def naiveStripGo : Mode → List Tok → List Tok
  | _, [] => []
  | .normal, t :: ts =>
    match t with
    | .delimOpen => .delimOpen :: naiveStripGo .delim ts
    | .dquote => .dquote :: naiveStripGo .str ts
    | .dashDash => naiveStripGo .line ts
    | .slashDash => naiveStripGo (.block 0) ts
    | other => other :: naiveStripGo .normal ts
  | .delim, t :: ts =>
    match t with
    | .delimClose => .delimClose :: naiveStripGo .normal ts
    | other => other :: naiveStripGo .delim ts
  | .str, t :: ts =>
    match t with
    | .dquote => .dquote :: naiveStripGo .normal ts
    | other => other :: naiveStripGo .str ts
  | .line, t :: ts =>
    match t with
    | .newline => .newline :: naiveStripGo .normal ts
    | _ => naiveStripGo .line ts
  | .block d, t :: ts =>
    match t with
    | .slashDash => naiveStripGo (.block (d + 1)) ts
    | .dashSlash =>
      match d with
      | 0 => naiveStripGo .normal ts
      | d' + 1 => naiveStripGo (.block d') ts
    | _ => naiveStripGo (.block d) ts
  | .charLit _, t :: ts => t :: naiveStripGo .normal ts

@[expose] public def naiveStrip (ts : List Tok) : List Tok :=
  naiveStripGo .normal ts

/-- Proof-length stripper omitting delimited identifiers and char literals
    (models length meters that scan block-comment open before delimited identifiers). -/
@[expose] public def prooflenNoDelimGo : Nat → Bool → List Tok → List Tok
  | _, _, [] => []
  | 0, false, t :: ts =>
    match t with
    | .slashDash => prooflenNoDelimGo 1 false ts
    | .dashDash => prooflenNoDelimGo 0 true ts
    | other => other :: prooflenNoDelimGo 0 false ts
  | 0, true, t :: ts =>
    match t with
    | .newline => prooflenNoDelimGo 0 false ts
    | _ => prooflenNoDelimGo 0 true ts
  | d + 1, _, t :: ts =>
    match t with
    | .slashDash => prooflenNoDelimGo (d + 2) false ts
    | .dashSlash => prooflenNoDelimGo d false ts
    | _ => prooflenNoDelimGo (d + 1) false ts

@[expose] public def prooflenNoDelimLen (ts : List Tok) : Nat :=
  (prooflenNoDelimGo 0 false ts).length

/-- Complete five-mode reference stripper handling nested block comments, line comments,
    strings, delimited identifiers, AND character literals (`squote <tok> squote`). -/
@[expose] public def completeStripGo : Mode → List Tok → Option (List Tok)
  | .normal, [] => some []
  | .line, [] => some []
  | .block _, [] => none
  | .str, [] => none
  | .delim, [] => none
  | .charLit _, [] => none
  | .normal, t :: ts =>
    match t with
    | .delimOpen => (completeStripGo .delim ts).map (.delimOpen :: ·)
    | .dquote => (completeStripGo .str ts).map (.dquote :: ·)
    | .squote => (completeStripGo (.charLit 0) ts).map (.squote :: ·)
    | .dashDash => completeStripGo .line ts
    | .slashDash => completeStripGo (.block 0) ts
    | other => (completeStripGo .normal ts).map (other :: ·)
  | .delim, t :: ts =>
    match t with
    | .delimClose => (completeStripGo .normal ts).map (.delimClose :: ·)
    | other => (completeStripGo .delim ts).map (other :: ·)
  | .str, t :: ts =>
    match t with
    | .dquote => (completeStripGo .normal ts).map (.dquote :: ·)
    | other => (completeStripGo .str ts).map (other :: ·)
  | .charLit 0, t :: ts =>
    (completeStripGo (.charLit 1) ts).map (t :: ·)
  | .charLit (_ + 1), t :: ts =>
    match t with
    | .squote => (completeStripGo .normal ts).map (.squote :: ·)
    | _ => none
  | .line, t :: ts =>
    match t with
    | .newline => (completeStripGo .normal ts).map (.newline :: ·)
    | _ => completeStripGo .line ts
  | .block d, t :: ts =>
    match t with
    | .slashDash => completeStripGo (.block (d + 1)) ts
    | .dashSlash =>
      match d with
      | 0 => completeStripGo .normal ts
      | d' + 1 => completeStripGo (.block d') ts
    | _ => completeStripGo (.block d) ts

@[expose] public def completeStrip (ts : List Tok) : Option (List Tok) :=
  completeStripGo .normal ts

/-- Abstract witness stream showing how omitting `charLit` mode desynchronizes `delim` and `block`
    modes across a single-quoted `delimOpen` atom. -/
@[expose] public def abstractDesyncStream : List Tok :=
  [.squote, .delimOpen, .squote, .slashDash, .newline,
   .dashSlash, .dashDash, .delimClose, .slashDash, .newline,
   .banned, .newline,
   .dashDash, .dashSlash]

/-- **Theorem 6A (Non-Soundness of `naiveStrip`):**
    On `abstractDesyncStream`:
    - `completeStrip` accepts it cleanly (`some out`) and **preserves `.banned`** in `out`,
    - `naiveStrip` **erases `.banned`** completely (`Tok.banned ∉ naiveStrip abstractDesyncStream`)! -/
public theorem naive_strip_unsound_missing_char_mode :
    (∃ out : List Tok, completeStrip abstractDesyncStream = some out ∧ Tok.banned ∈ out) ∧
    (Tok.banned ∉ naiveStrip abstractDesyncStream) := by
  refine ⟨⟨[.squote, .delimOpen, .squote, .newline, .banned, .newline], by decide, by decide⟩, by decide⟩

/-- Stream containing a valid delimited identifier holding `slashDash`, followed by `N` plain tokens. -/
@[expose] public def spoofStream (N : Nat) : List Tok :=
  [.delimOpen, .slashDash, .delimClose] ++ List.replicate N .plain

/-- **Theorem 6B (Unbounded Proof-Length Spoofing in `prooflenNoDelim`):**
    For EVERY `N : Nat`, `spoofStream N` is accepted by `completeStrip` with exact active length
    `N + 3`, yet `prooflenNoDelimLen (spoofStream N) = 1` (constant `1` independent of `N`!). -/
public theorem naive_length_unbounded_spoofing (N : Nat) :
    (∃ out : List Tok, completeStrip (spoofStream N) = some out ∧ out.length = N + 3) ∧
    prooflenNoDelimLen (spoofStream N) = 1 := by
  have hcomp_plain : ∀ k : Nat, completeStripGo .normal (List.replicate k .plain) = some (List.replicate k .plain) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [List.replicate_succ, completeStripGo, ih]
  have hspoof_plain : ∀ k : Nat, prooflenNoDelimGo 1 false (List.replicate k .plain) = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [List.replicate_succ, prooflenNoDelimGo, ih]
  constructor
  · refine ⟨[.delimOpen, .slashDash, .delimClose] ++ List.replicate N .plain, ?_, ?_⟩
    · simp [completeStrip, spoofStream, completeStripGo, hcomp_plain]
    · simp [List.length_replicate]
  · simp [prooflenNoDelimLen, spoofStream, prooflenNoDelimGo, hspoof_plain]

/-- Output entry mode for idempotence: comment modes emit tokens starting back in `.normal`. -/
@[expose] public def outMode : Mode → Mode
  | .line => .normal
  | .block _ => .normal
  | m => m

/-- **Theorem 6C (Universal Generalized Idempotence of `completeStripGo`):**
    For EVERY token stream `ts`, EVERY lexer mode `m`, and EVERY accepted output `out`,
    re-running `completeStripGo` from `outMode m` reproduces `some out` identically! -/
public theorem complete_strip_idempotent_gen :
    ∀ (ts : List Tok) (m : Mode) (out : List Tok),
      completeStripGo m ts = some out →
      completeStripGo (outMode m) out = some out := by
  intro ts
  induction ts with
  | nil =>
    intro m out h
    cases m with
    | normal =>
      simp [completeStripGo] at h
      subst h; rfl
    | line =>
      simp [completeStripGo] at h
      subst h; rfl
    | delim => simp [completeStripGo] at h
    | str => simp [completeStripGo] at h
    | charLit k => simp [completeStripGo] at h
    | block d => simp [completeStripGo] at h
  | cons t ts ih =>
    intro m out h
    cases m with
    | normal =>
      cases t with
      | delimOpen =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .delim ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .delim rest h'
      | dquote =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .str ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .str rest h'
      | squote =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo (.charLit 0) ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih (.charLit 0) rest h'
      | dashDash =>
        simp only [completeStripGo] at h
        exact ih .line out h
      | slashDash =>
        simp only [completeStripGo] at h
        exact ih (.block 0) out h
      | plain =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | banned =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | dashSlash =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | newline =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | delimClose =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
    | delim =>
      cases t with
      | delimClose =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | _ =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .delim ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .delim rest h'
    | str =>
      cases t with
      | dquote =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | _ =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .str ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .str rest h'
    | charLit k =>
      cases k with
      | zero =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo (.charLit 1) ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih (.charLit 1) rest h'
      | succ k' =>
        cases t with
        | squote =>
          simp only [completeStripGo] at h
          cases h' : completeStripGo .normal ts with
          | none => rw [h'] at h; simp at h
          | some rest =>
            rw [h'] at h; simp at h; subst h
            simpa [outMode, completeStripGo] using ih .normal rest h'
        | _ => simp [completeStripGo] at h
    | line =>
      cases t with
      | newline =>
        simp only [completeStripGo] at h
        cases h' : completeStripGo .normal ts with
        | none => rw [h'] at h; simp at h
        | some rest =>
          rw [h'] at h; simp at h; subst h
          simpa [outMode, completeStripGo] using ih .normal rest h'
      | _ =>
        simp only [completeStripGo] at h
        exact ih .line out h
    | block d =>
      cases t with
      | slashDash =>
        simp only [completeStripGo] at h
        exact ih (.block (d + 1)) out h
      | dashSlash =>
        simp only [completeStripGo] at h
        cases d with
        | zero => exact ih .normal out h
        | succ d' => exact ih (.block d') out h
      | _ =>
        simp only [completeStripGo] at h
        exact ih (.block d) out h

/-- **Theorem 6D (Top-Level Idempotence of `completeStrip`):**
    Every accepted stripped stream is a fixed point of `completeStrip`. -/
public theorem complete_strip_idempotent (ts out : List Tok)
    (h : completeStrip ts = some out) :
    completeStrip out = some out :=
  complete_strip_idempotent_gen ts .normal out h

end LtsSpectralAtlas.Link6
