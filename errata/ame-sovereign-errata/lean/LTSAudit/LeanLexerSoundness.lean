module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Chain B: Formal Lean 4 Lexer Soundness & Char-Literal Desynchronization Theorem

Formalizes two total 1-character-per-step deterministic finite-state comment strippers
(strictly structurally recursive on `List Char`, zero `WellFounded.fix`, zero `Classical.choice`):
- `naiveStripAux`: models a char-oblivious Lean comment stripper (`"..."`, `«...»`, `--`,
  nested `/- ... -/`, omitting `'...'` char literals).
- `charAwareStripAux`: the repaired total automaton adding Lean 4 `'...'` char literals
  and backslash escapes (`\'`, `\\`, etc.).

Proves:
1. `naive_lexer_desync_witness`: On `def c : Char := '«' -- » /-\nLIVE_TOKEN\n-- -/\n`,
   `naiveStripAux` erases `LIVE_TOKEN` completely while `charAwareStripAux` preserves it.
2. `charAware_single_char_invariant`: Any valid `'c'` transitions strictly back to `.code`.
3. `charAware_escaped_char_invariant`: Any valid `'\e'` transitions strictly back to `.code`.
4. `charAware_line_comment_recovers`: Any `-- <cmt>\n<rest>` recovers `.code` cleanly at `\n`.
5. `charAware_immune_to_char_comment_desync`: Any `'c'--<cmt>\n<rest>` preserves `<rest>`.
-/

@[expose] public section

namespace LTSAudit.LeanLexerSoundness

inductive NaiveMode where
  | code
  | codeDash
  | codeSlash
  | str
  | strEsc
  | guil
  | lineComment
  | blockComment (depth : Nat)
  | blockSlash (depth : Nat)
  | blockDash (depth : Nat)
  deriving DecidableEq, Repr

inductive SafeMode where
  | code
  | codeDash
  | codeSlash
  | charOpen
  | charGot (ch : Char)
  | charEsc
  | charEscGot (e : Char)
  | str
  | strEsc
  | guil
  | lineComment
  | blockComment (depth : Nat)
  | blockSlash (depth : Nat)
  | blockDash (depth : Nat)
  deriving DecidableEq, Repr

/-- Pure 1-character-per-step char-oblivious comment stripper (structural recursion on `List Char`). -/
def naiveStripAux (m : NaiveMode) : List Char → List Char
  | [] =>
    match m with
    | .codeDash => ['-']
    | .codeSlash => ['/']
    | _ => []
  | c :: rest =>
    match m with
    | .code =>
      if c == '"' then '"' :: naiveStripAux .str rest
      else if c == '«' then '«' :: naiveStripAux .guil rest
      else if c == '-' then naiveStripAux .codeDash rest
      else if c == '/' then naiveStripAux .codeSlash rest
      else c :: naiveStripAux .code rest
    | .codeDash =>
      if c == '-' then ' ' :: ' ' :: naiveStripAux .lineComment rest
      else if c == '"' then '-' :: '"' :: naiveStripAux .str rest
      else if c == '«' then '-' :: '«' :: naiveStripAux .guil rest
      else if c == '/' then '-' :: naiveStripAux .codeSlash rest
      else '-' :: c :: naiveStripAux .code rest
    | .codeSlash =>
      if c == '-' then ' ' :: ' ' :: naiveStripAux (.blockComment 0) rest
      else if c == '"' then '/' :: '"' :: naiveStripAux .str rest
      else if c == '«' then '/' :: '«' :: naiveStripAux .guil rest
      else if c == '/' then '/' :: naiveStripAux .codeSlash rest
      else '/' :: c :: naiveStripAux .code rest
    | .str =>
      if c == '\\' then '\\' :: naiveStripAux .strEsc rest
      else if c == '"' then '"' :: naiveStripAux .code rest
      else c :: naiveStripAux .str rest
    | .strEsc => c :: naiveStripAux .str rest
    | .guil =>
      if c == '»' then '»' :: naiveStripAux .code rest
      else c :: naiveStripAux .guil rest
    | .lineComment =>
      if c == '\n' then '\n' :: naiveStripAux .code rest
      else ' ' :: naiveStripAux .lineComment rest
    | .blockComment d =>
      if c == '/' then ' ' :: naiveStripAux (.blockSlash d) rest
      else if c == '-' then ' ' :: naiveStripAux (.blockDash d) rest
      else if c == '\n' then '\n' :: naiveStripAux (.blockComment d) rest
      else ' ' :: naiveStripAux (.blockComment d) rest
    | .blockSlash d =>
      if c == '-' then ' ' :: naiveStripAux (.blockComment (d + 1)) rest
      else if c == '/' then ' ' :: naiveStripAux (.blockSlash d) rest
      else if c == '\n' then '\n' :: naiveStripAux (.blockComment d) rest
      else ' ' :: naiveStripAux (.blockComment d) rest
    | .blockDash d =>
      if c == '/' then
        match d with
        | 0 => ' ' :: naiveStripAux .code rest
        | d' + 1 => ' ' :: naiveStripAux (.blockComment d') rest
      else if c == '-' then ' ' :: naiveStripAux (.blockDash d) rest
      else if c == '\n' then '\n' :: naiveStripAux (.blockComment d) rest
      else ' ' :: naiveStripAux (.blockComment d) rest

def naiveStrip (s : String) : String :=
  String.ofList (naiveStripAux .code s.toList)

/-- Pure 1-character-per-step char-aware comment stripper (structural recursion on `List Char`). -/
def charAwareStripAux (m : SafeMode) : List Char → List Char
  | [] =>
    match m with
    | .codeDash => ['-']
    | .codeSlash => ['/']
    | .charOpen => ['\'']
    | .charGot ch => ['\'', ch]
    | .charEsc => ['\'', '\\']
    | .charEscGot e => ['\'', '\\', e]
    | _ => []
  | c :: rest =>
    match m with
    | .code =>
      if c == '"' then '"' :: charAwareStripAux .str rest
      else if c == '\'' then charAwareStripAux .charOpen rest
      else if c == '«' then '«' :: charAwareStripAux .guil rest
      else if c == '-' then charAwareStripAux .codeDash rest
      else if c == '/' then charAwareStripAux .codeSlash rest
      else c :: charAwareStripAux .code rest
    | .codeDash =>
      if c == '-' then ' ' :: ' ' :: charAwareStripAux .lineComment rest
      else if c == '"' then '-' :: '"' :: charAwareStripAux .str rest
      else if c == '\'' then '-' :: charAwareStripAux .charOpen rest
      else if c == '«' then '-' :: '«' :: charAwareStripAux .guil rest
      else if c == '/' then '-' :: charAwareStripAux .codeSlash rest
      else '-' :: c :: charAwareStripAux .code rest
    | .codeSlash =>
      if c == '-' then ' ' :: ' ' :: charAwareStripAux (.blockComment 0) rest
      else if c == '"' then '/' :: '"' :: charAwareStripAux .str rest
      else if c == '\'' then '/' :: charAwareStripAux .charOpen rest
      else if c == '«' then '/' :: '«' :: charAwareStripAux .guil rest
      else if c == '/' then '/' :: charAwareStripAux .codeSlash rest
      else '/' :: c :: charAwareStripAux .code rest
    | .charOpen =>
      if c == '\\' then charAwareStripAux .charEsc rest
      else if c == '\'' || c == '\n' then '\'' :: c :: charAwareStripAux .code rest
      else charAwareStripAux (.charGot c) rest
    | .charGot ch =>
      if c == '\'' then '\'' :: ch :: '\'' :: charAwareStripAux .code rest
      else '\'' :: ch :: c :: charAwareStripAux .code rest
    | .charEsc =>
      charAwareStripAux (.charEscGot c) rest
    | .charEscGot e =>
      if c == '\'' then '\'' :: '\\' :: e :: '\'' :: charAwareStripAux .code rest
      else '\'' :: '\\' :: e :: c :: charAwareStripAux .code rest
    | .str =>
      if c == '\\' then '\\' :: charAwareStripAux .strEsc rest
      else if c == '"' then '"' :: charAwareStripAux .code rest
      else c :: charAwareStripAux .str rest
    | .strEsc => c :: charAwareStripAux .str rest
    | .guil =>
      if c == '»' then '»' :: charAwareStripAux .code rest
      else c :: charAwareStripAux .guil rest
    | .lineComment =>
      if c == '\n' then '\n' :: charAwareStripAux .code rest
      else ' ' :: charAwareStripAux .lineComment rest
    | .blockComment d =>
      if c == '/' then ' ' :: charAwareStripAux (.blockSlash d) rest
      else if c == '-' then ' ' :: charAwareStripAux (.blockDash d) rest
      else if c == '\n' then '\n' :: charAwareStripAux (.blockComment d) rest
      else ' ' :: charAwareStripAux (.blockComment d) rest
    | .blockSlash d =>
      if c == '-' then ' ' :: charAwareStripAux (.blockComment (d + 1)) rest
      else if c == '/' then ' ' :: charAwareStripAux (.blockSlash d) rest
      else if c == '\n' then '\n' :: charAwareStripAux (.blockComment d) rest
      else ' ' :: charAwareStripAux (.blockComment d) rest
    | .blockDash d =>
      if c == '/' then
        match d with
        | 0 => ' ' :: charAwareStripAux .code rest
        | d' + 1 => ' ' :: charAwareStripAux (.blockComment d') rest
      else if c == '-' then ' ' :: charAwareStripAux (.blockDash d) rest
      else if c == '\n' then '\n' :: charAwareStripAux (.blockComment d) rest
      else ' ' :: charAwareStripAux (.blockComment d) rest

def charAwareStrip (s : String) : String :=
  String.ofList (charAwareStripAux .code s.toList)

def containsSublist (needle haystack : List Char) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: rest =>
    if haystack.take needle.length == needle then true
    else containsSublist needle rest

def desyncWitness : List Char :=
  ['d','e','f',' ','c',' ',':',' ','C','h','a','r',' ',':','=',' ',
   '\'','«','\'',' ','-','-',' ','»',' ','/','-','\n',
   'L','I','V','E','_','T','O','K','E','N','\n',
   '-','-',' ','-','/','\n']

def liveToken : List Char :=
  ['L','I','V','E','_','T','O','K','E','N']

theorem naive_lexer_desync_witness :
    containsSublist liveToken (naiveStripAux .code desyncWitness) = false ∧
    containsSublist liveToken (charAwareStripAux .code desyncWitness) = true := by
  decide

theorem charAware_single_char_invariant (c : Char) (rest : List Char)
    (h1 : c ≠ '\\') (h2 : c ≠ '\'') (h3 : c ≠ '\n') :
    charAwareStripAux .code ('\'' :: c :: '\'' :: rest) =
      '\'' :: c :: '\'' :: charAwareStripAux .code rest := by
  have hb1 : (c == '\\') = false := beq_false_of_ne h1
  have hb2 : (c == '\'') = false := beq_false_of_ne h2
  have hb3 : (c == '\n') = false := beq_false_of_ne h3
  simp [charAwareStripAux, hb1, hb2, hb3]

theorem charAware_escaped_char_invariant (e : Char) (rest : List Char) :
    charAwareStripAux .code ('\'' :: '\\' :: e :: '\'' :: rest) =
      '\'' :: '\\' :: e :: '\'' :: charAwareStripAux .code rest := by
  simp [charAwareStripAux]

theorem charAware_line_comment_recovers (cmt rest : List Char)
    (hno_nl : ∀ ch, ch ∈ cmt → ch ≠ '\n') :
    charAwareStripAux .lineComment (cmt ++ '\n' :: rest) =
      List.replicate cmt.length ' ' ++ '\n' :: charAwareStripAux .code rest := by
  induction cmt with
  | nil =>
    simp [charAwareStripAux]
  | cons ch t ih =>
    have hne : ch ≠ '\n' := hno_nl ch (List.Mem.head _)
    have hrest : ∀ x, x ∈ t → x ≠ '\n' := fun x hx => hno_nl x (List.Mem.tail _ hx)
    have hbeq : (ch == '\n') = false := beq_false_of_ne hne
    simp only [List.cons_append, List.length_cons, List.replicate_succ]
    change (if ch == '\n' then '\n' :: charAwareStripAux .code (t ++ '\n' :: rest)
            else ' ' :: charAwareStripAux .lineComment (t ++ '\n' :: rest)) = _
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih hrest]

theorem charAware_immune_to_char_comment_desync (c : Char) (cmt rest : List Char)
    (h1 : c ≠ '\\') (h2 : c ≠ '\'') (h3 : c ≠ '\n')
    (hno_nl : ∀ ch, ch ∈ cmt → ch ≠ '\n') :
    charAwareStripAux .code
      ('\'' :: c :: '\'' :: '-' :: '-' :: (cmt ++ '\n' :: rest)) =
      '\'' :: c :: '\'' :: ' ' :: ' ' ::
        (List.replicate cmt.length ' ' ++ '\n' :: charAwareStripAux .code rest) := by
  rw [charAware_single_char_invariant c _ h1 h2 h3]
  have hdash : charAwareStripAux .code ('-' :: '-' :: (cmt ++ '\n' :: rest)) =
      ' ' :: ' ' :: charAwareStripAux .lineComment (cmt ++ '\n' :: rest) := by
    simp [charAwareStripAux]
  rw [hdash, charAware_line_comment_recovers cmt rest hno_nl]

end LTSAudit.LeanLexerSoundness
