import KiwiLean.S0047.RequiredTen
import OAI.RepresentationTheory.Saxl.StripReduction
namespace KiwiLean.S0047
open YoungDiagram OAI.Saxl

theorem staircase_four_eq_finiteSource : staircase 4 = finiteSource 0 := by
  ext ⟨i,j⟩
  change (i,j) ∈ staircase 4 ↔ (i,j) ∈ finiteSource 0
  rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen,staircase_rowLen,←readRow_rowLens,finiteSource_zero_rows]
  by_cases hi : i < 4
  · interval_cases i <;> rfl
  · have hs : ([4,3,2,1] : List ℕ)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
    simp [readRow,hs,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hi)]
#print axioms staircase_four_eq_finiteSource
end KiwiLean.S0047
