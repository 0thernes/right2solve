import OMAStatements.S_arxiv_1801_04636
import Mathlib

namespace OMA.P_arxiv_1801_04636

open Set Filter OMA.S_arxiv_1801_04636

theorem solution_main : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  obtain ⟨b, hb⟩ := (hK.image hf).bddBelow
  constructor
  · rintro y ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    show limsup (fun n : ℕ => f (orbit (n : ℤ) x)) atTop ≤ t
    apply Filter.limsup_le_of_le
    · refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨b, ?_⟩
      refine Filter.eventually_map.2 (Filter.Eventually.of_forall (fun n => ?_))
      exact hb ⟨orbit (n : ℤ) x, hinv x hxK n, rfl⟩
    · exact Filter.Eventually.of_forall (fun n => hxt n)
  · rintro y ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    show (⨆ n : ℤ, f (orbit n x)) ≤ t
    exact ciSup_le hxt

end OMA.P_arxiv_1801_04636

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main :=
  OMA.P_arxiv_1801_04636.solution_main
