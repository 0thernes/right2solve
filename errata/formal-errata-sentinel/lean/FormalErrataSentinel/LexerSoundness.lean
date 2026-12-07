module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import FormalErrataSentinel.Definitions

/-!
# Lexical Soundness & Desynchronization Proofs (`LexerSoundness.lean`)

Zero-Mathlib, zero-`Classical.choice` proofs of:
1. Universal unpatched LTS `lint.py` payload erasure (`lts_desync_erases_arbitrary_payload`).
2. Universal patched 6-state lexer payload preservation (`fixed_lexer_preserves_arbitrary_payload`).
3. Concrete `axiom bogus : False` desync & `'"'` char-literal witnesses.
-/

namespace FormalErrataSentinel

@[expose] public section

/-- `ltsStripLoop` at `depth = 1` skips every character of a plain payload `s` before `tail`. -/
theorem ltsStripLoop_depth1_skips_plain :
    ∀ (s tail acc : List Char) (fuel : Nat),
      IsPlainCode s → s.length ≤ fuel →
      ltsStripLoop fuel 1 (s ++ tail) acc = ltsStripLoop (fuel - s.length) 1 tail acc := by
  intro s
  induction s with
  | nil =>
      intro tail acc fuel _ _
      simp
  | cons c cs ih =>
      intro tail acc fuel hplain hlen
      cases fuel with
      | zero => simp at hlen
      | succ f =>
          have hc := hplain c (by simp)
          have hcs : IsPlainCode cs := fun x hx => hplain x (by simp [hx])
          have hc_ne_slash : c ≠ '/' := hc.2.2.2.2.1
          have hc_ne_dash : c ≠ '-' := hc.2.2.2.2.2
          have hstep : ltsStripLoop (f + 1) 1 (c :: (cs ++ tail)) acc =
              ltsStripLoop f 1 (cs ++ tail) acc := by
            simp [ltsStripLoop, hc_ne_slash, hc_ne_dash]
          change ltsStripLoop (f + 1) 1 (c :: (cs ++ tail)) acc = _
          rw [hstep]
          have hlen' : cs.length ≤ f := by simp at hlen; omega
          rw [ih tail acc f hcs hlen']
          have hsub : f - cs.length = f + 1 - (c :: cs).length := by simp
          rw [hsub]

/-- `fixedStripLoop` at `depth = 0` emits EVERY character of a plain payload `s` verbatim. -/
theorem fixedStripLoop_depth0_preserves_plain :
    ∀ (s tail acc : List Char) (fuel : Nat),
      IsPlainCode s → s.length ≤ fuel →
      fixedStripLoop fuel 0 (s ++ tail) acc =
        fixedStripLoop (fuel - s.length) 0 tail (s.reverse ++ acc) := by
  intro s
  induction s with
  | nil =>
      intro tail acc fuel _ _
      simp
  | cons c cs ih =>
      intro tail acc fuel hplain hlen
      cases fuel with
      | zero => simp at hlen
      | succ f =>
          have hc := hplain c (by simp)
          have hcs : IsPlainCode cs := fun x hx => hplain x (by simp [hx])
          have h1 : c ≠ '\'' := hc.1
          have h2 : c ≠ '"' := hc.2.1
          have h3 : c ≠ '«' := hc.2.2.1
          have h5 : c ≠ '/' := hc.2.2.2.2.1
          have h6 : c ≠ '-' := hc.2.2.2.2.2
          have hstep : fixedStripLoop (f + 1) 0 (c :: (cs ++ tail)) acc =
              fixedStripLoop f 0 (cs ++ tail) (c :: acc) := by
            simp [fixedStripLoop, h1, h2, h3, h5, h6]
          change fixedStripLoop (f + 1) 0 (c :: (cs ++ tail)) acc = _
          rw [hstep]
          have hlen' : cs.length ≤ f := by simp at hlen; omega
          rw [ih tail (c :: acc) f hcs hlen']
          have hsub : f - cs.length = f + 1 - (c :: cs).length := by simp
          rw [hsub]
          simp [List.append_assoc]

/-- Prefix reduction of `ltsStripLoop` on `desyncPrefix ++ rest`: enters `depth = 1`! -/
theorem ltsStripLoop_desyncPrefix (rest : List Char) (k : Nat) :
    ltsStripLoop (k + 21) 0 (desyncPrefix ++ rest) [] =
      ltsStripLoop k 1 rest
        [' ', '»', ' ', '-', '-', ' ', '\'', '«', '\'', ' ', '=', ':', ' ', 'r', 'a', 'h', 'C', ' ', ':', ' ', 'c', ' ', 'f', 'e', 'd'] := by
  rfl

/-- Suffix reduction of `ltsStripLoop` at `depth = 1` on `desyncSuffix`: cleanly closes `depth`
back to `0` and returns `ok = true` with zero payload characters emitted! -/
theorem ltsStripLoop_desyncSuffix (acc : List Char) (k : Nat) :
    ltsStripLoop (k + 7) 1 desyncSuffix acc = (acc.reverse ++ ['\n'], true) := by
  change (('\n' :: acc).reverse, true) = (acc.reverse ++ ['\n'], true)
  simp

/-- **Headline Theorem 1A (Universal Unpatched LTS `lint.py` Payload-Erasure Theorem):**
For EVERY plain active Lean payload `payload` (`IsPlainCode payload`),
`ltsStripComments (wrapDesync payload)` returns the constant output `ltsDesyncOut`
with `ok = true` — 100% independent of `payload`! -/
theorem lts_desync_erases_arbitrary_payload (payload : List Char) (hp : IsPlainCode payload) :
    ltsStripComments (wrapDesync payload) = (ltsDesyncOut, true) := by
  unfold ltsStripComments wrapDesync
  have hlen : (desyncPrefix ++ payload ++ desyncSuffix).length + 1 =
      (payload.length + 15) + 21 := by
    simp [desyncPrefix, desyncSuffix]
  rw [hlen, List.append_assoc, ltsStripLoop_desyncPrefix]
  have hle : payload.length ≤ payload.length + 15 := by omega
  rw [ltsStripLoop_depth1_skips_plain payload desyncSuffix _ (payload.length + 15) hp hle]
  have hrem : payload.length + 15 - payload.length = 8 + 7 := by omega
  rw [hrem, ltsStripLoop_desyncSuffix]
  rfl

/-- Prefix reduction of patched `fixedStripLoop` on `desyncPrefix ++ rest`: stays at `depth = 0`! -/
theorem fixedStripLoop_desyncPrefix (rest : List Char) (k : Nat) :
    fixedStripLoop (k + 20) 0 (desyncPrefix ++ rest) [] =
      fixedStripLoop k 0 rest fixedDesyncOutPrefix.reverse := by
  let pre16 : List Char :=
    ['d', 'e', 'f', ' ', 'c', ' ', ':', ' ', 'C', 'h', 'a', 'r', ' ', ':', '=', ' ']
  have hsplit : desyncPrefix =
      pre16 ++ ['\'', '«', '\'', ' ', '-', '-', ' ', '»', ' ', '/', '-', '\n'] := rfl
  have hp16 : IsPlainCode pre16 := by
    intro c hc
    simp only [pre16, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hlen16 : pre16.length = 16 := rfl
  rw [hsplit, List.append_assoc,
      fixedStripLoop_depth0_preserves_plain pre16 _ [] (k + 20) hp16 (by omega)]
  have hrem : k + 20 - pre16.length = k + 4 := by omega
  rw [hrem]
  rfl

/-- Suffix reduction of patched `fixedStripLoop` at `depth = 0` on `desyncSuffix`: skips the
trailing line comment cleanly while preserving all preceding tokens! -/
theorem fixedStripLoop_desyncSuffix (acc : List Char) (k : Nat) :
    fixedStripLoop (k + 4) 0 desyncSuffix acc = (acc.reverse ++ ['\n', '\n'], true) := by
  change (('\n' :: '\n' :: acc).reverse, true) = (acc.reverse ++ ['\n', '\n'], true)
  simp [List.append_assoc]

/-- **Headline Theorem 1B (Universal Patched `L_fixed` Payload-Preservation Theorem):**
For EVERY plain active Lean payload `payload` (`IsPlainCode payload`), the patched 6-state
lexer `fixedStripComments (wrapDesync payload)` returns `ok = true` AND preserves `payload`
verbatim in its stripped output! -/
theorem fixed_lexer_preserves_arbitrary_payload (payload : List Char) (hp : IsPlainCode payload) :
    fixedStripComments (wrapDesync payload) =
      (fixedDesyncOutPrefix ++ payload ++ ['\n', '\n'], true) := by
  unfold fixedStripComments wrapDesync
  have hlen : (desyncPrefix ++ payload ++ desyncSuffix).length + 1 =
      (payload.length + 16) + 20 := by
    simp [desyncPrefix, desyncSuffix]
  rw [hlen, List.append_assoc, fixedStripLoop_desyncPrefix]
  have hle : payload.length ≤ payload.length + 16 := by omega
  rw [fixedStripLoop_depth0_preserves_plain payload desyncSuffix _ (payload.length + 16) hp hle]
  have hrem : payload.length + 16 - payload.length = 12 + 4 := by omega
  rw [hrem, fixedStripLoop_desyncSuffix]
  simp [List.reverse_append]

/-- Concrete witness: `"axiom bogus : False"` is completely erased by `ltsStripComments`
while `fixedStripComments` preserves it intact! -/
theorem concrete_axiom_desync_witness :
    let src := wrapDesync axiomPayload
    (ltsStripComments src).2 = true ∧
    containsSublist axiomKeyword (ltsStripComments src).1 = false ∧
    (fixedStripComments src).2 = true ∧
    containsSublist axiomKeyword (fixedStripComments src).1 = true := by
  decide

/-- Concrete witness for `'\"'` char-literal preservation in `fixedStripComments`. -/
theorem concrete_quote_char_fixed :
    (fixedStripComments quoteCharSample).2 = true ∧
    containsSublist ['o', 'k'] (fixedStripComments quoteCharSample).1 = true := by
  decide

end

end FormalErrataSentinel
