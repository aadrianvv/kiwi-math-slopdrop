import KiwiLean.S0047.FiniteTrianglePeelTable
import KiwiLean.S0047.FiniteUniversalPeel
import KiwiLean.S0047.StaircaseComplete

/-! Twenty-three finite atlas entries admit a staircase donor.
Their first-row strip argument is unconditional, even when the
previous finite source in that degree range is still unknown. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

theorem tri_rows (a : Fin 23) : rowsShape (triRows (triRank a)) = staircase (triRank a) := by
  obtain ⟨_,_,_,_,_,_,test⟩ := tri_ok a
  let m := triRank a
  let u := triRows m
  have E : columnShape u = staircase m := by
    apply eq_of_rows
    intro i
    rw [columnShape_rowLen,staircase_rowLen]
    by_cases small : i < u.sum+m+1
    · exact test ⟨i,small⟩
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ i)]
    apply List.countP_eq_zero.mpr
    intro x hx
    have := List.le_sum_of_mem hx
    simp [show ¬i<x by omega]
  exact (congrArg transpose E).trans (staircase_transpose m)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem finite_staircase_strip (a : Fin 23) (μ : YoungDiagram)
    (V : Tableau ((triIndex a).val+10) μ)
    (room : μ.rowLen 1+triGap a ≤ μ.rowLen 0)
    (width : 2+triGap a ≤ μ.rowLen 0) (height : 3 ≤ μ.colLen 0) :
    Both (finiteSource (triIndex a)) μ := by
  obtain ⟨large,C,D,pay,turn,perm,_⟩ := tri_ok a
  have size : μ.card = (staircase (triRank a)).card+triGap a := by
    rw [staircase_card,pay]
    simpa using (Fintype.card_congr V).symm
  have A := supported_remainder _ (staircase_complete large) μ size room width height
  rw [←tri_rows a] at A
  have H := trivial_packets_both A C D turn perm
  rw [source_as_rows] at H
  change Both (finiteSource (triIndex a)) (hAdd (stripRemainder μ (triGap a)) (rect 1 (triGap a))) at H
  rwa [strip_restore room] at H

#print axioms finite_staircase_strip
end
end KiwiLean.S0047.FiniteCore
