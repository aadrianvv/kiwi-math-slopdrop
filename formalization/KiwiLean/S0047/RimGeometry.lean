import KiwiLean.S0047.RimRows
import TauCeti.Combinatorics.Young.RimHook

/-! Equivalence of the bounded list test and genuine geometric rim-hook removal. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

@[simp] theorem changedRows_rowLens (μ ν : YoungDiagram) :
    changedRows μ.rowLens ν.rowLens = μ.rimHookRows ν := by
  ext i
  simp only [changedRows,mem_filter,mem_range,readRow_rowLens,mem_rimHookRows]
  constructor
  · exact And.right
  · intro h
    have hi : i < μ.rowLens.length := by
      rw [length_rowLens, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
      omega
    exact ⟨hi.trans_le (le_max_left _ _),h⟩

@[simp] theorem rowRimTest_rowLens (μ ν : YoungDiagram) :
    rowRimTest μ.rowLens ν.rowLens = true ↔ μ.IsRimHook ν := by
  simp only [rowRimTest, changedRows_rowLens, decide_eq_true_eq, readRow_rowLens, mem_range]
  constructor
  · rintro ⟨hl, ⟨a,ha,b,hb,hab⟩, hs⟩
    refine ⟨le_of_forall_rowLen_le (fun i => ?_),?_,?_,?_⟩
    · by_cases hi : i < max μ.rowLens.length ν.rowLens.length
      · exact hl i hi
      · have : ν.colLen 0 ≤ i := by
          rw [← length_rowLens]
          exact (le_max_right _ _).trans (Nat.le_of_not_gt hi)
        rw [rowLen_eq_zero_of_colLen_le this]
        exact Nat.zero_le _
    · rintro rfl
      exact (lt_irrefl _) (mem_rimHookRows.mp ha)
    · constructor
      intro i hi j hj k hk
      apply mem_rimHookRows.mp
      have ei := mem_rimHookRows.mpr hi
      have ej := mem_rimHookRows.mpr hj
      rw [hab,mem_Icc] at ei ej ⊢
      exact ⟨ei.1.trans hk.1,hk.2.trans ej.2⟩
    · exact fun i hi hi' => hs i (mem_rimHookRows.mpr hi) (mem_rimHookRows.mpr hi')
  · intro h
    obtain ⟨a,b,hle,he⟩ := h.exists_rimHookRows_eq_Icc
    refine ⟨fun i _ => rowLen_le_of_le h.le i, ⟨a,?_,b,?_,he⟩,?_⟩
    · rw [he,mem_Icc]; exact ⟨le_rfl,hle⟩
    · rw [he,mem_Icc]; exact ⟨hle,le_rfl⟩
    · exact fun i hi hi' => h.rowLen_succ i (mem_rimHookRows.mp hi) (mem_rimHookRows.mp hi')

open scoped Classical in
theorem rowRimWeight_rowLens (μ ν : YoungDiagram) :
    rowRimWeight μ.rowLens ν.rowLens =
    if μ.IsRimHook ν then (-1:ℤ)^μ.rimHookHeight ν else 0 := by
  simp [rowRimWeight, rimHookHeight]

#print axioms rowRimWeight_rowLens
end KiwiLean.S0047
