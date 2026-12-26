import KiwiLean.S0047.FiniteSevenCodes
import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwentyEight
import KiwiLean.S0047.FiniteTwistResidual

/-! Reduction of degree thirty to annotated tails at each admissible
pair of leading row lengths. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source : finiteSource 20 = enlarged 7 0 2 (by decide) (by decide) := by
  let β := enlarged 7 0 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 7 0 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 8 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 20).rowLens = finiteSourceRows 20 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 20, 0 < i)
  change finiteSource 20 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 20).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 7 0 2 from funext col]
  rfl


def Covered : Prop := ∀ x y : ℕ, 5 ≤ x → x ≤ 13 → y ≤ x → x ≤ y+1 →
    ∃ hs, checked x y hs = true

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_30 {μ : YoungDiagram} (t : Tableau 30 μ) (H : Covered)
    (height : 7 ≤ μ.colLen 0) (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1) :
    Both (finiteSource 20) μ := by
  have area : μ.card = 30 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 13 := by
    have M := rowPrefix_le_card μ 7
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at M
    have pos (j : ℕ) (hj : j ≤ 6) : 0 < μ.rowLen j :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : j < μ.colLen 0))
    have := pos 2 (by decide)
    have := pos 3 (by decide)
    have := pos 4 (by decide)
    have := pos 5 (by decide)
    have := pos 6 (by decide)
    omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (2+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  obtain ⟨hs,ok⟩ := H _ _ wide small (μ.rowLen_anti _ _ (by decide)) thin
  obtain ⟨q,hit⟩ := scan_sound ok (suffix_mem area height rows)
  unfold pass at hit
  split at hit
  · apply Twist.Frame.transfer Twist.valid30.2.1 area height rows (by omega)
    · change 2 < ColumnLR.slimA (μ.rowLen 0)
      rw [ColumnLR.slimA,ite_eq_right (by omega : μ.rowLen 0 ≠ 2)]
      decide
    exact Or.inl (rank1_sound wide hit)
  have cut := of_decide_eq_true hit
  rw [←rows] at cut
  have F : candidate 7 0 1 = finiteSource 20 :=
    (candidate_eq_enlarged 7 0 1 (by decide)).trans source.symm
  have C : (candidate 7 0 1).card = 30 := by rw [F];exact finiteSource_card 20
  rw [←F]
  exact check_sound le_rfl rfl (by decide) (canonicalTableau _ C) t cut

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_30 (H : Covered) {μ : YoungDiagram} (t : Tableau 30 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 14) :
    Both (finiteSource 20) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 14 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 14 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 14 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 14 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=20) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩

  rw [show stripGap 14 = 2 by decide +kernel] at bound
  exact realize_30 t H h (by omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_covered (H : Covered) (a : Tableau 30 (finiteSource 20)) : OptimalSplitSource a := by
  refine strip_step 14 (degree_28_optimal _) ?_ a
  intro b μ t req height bound
  have R := narrow_30 H t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_covered
end
end KiwiLean.S0047.FiniteCore.Seven
