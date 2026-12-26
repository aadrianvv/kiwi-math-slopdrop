import KiwiLean.S0047.FiniteSevenThreeSupport
import KiwiLean.S0047.FiniteSevenThreeShift
import KiwiLean.S0047.FiniteSevenTips
import KiwiLean.S0047.FiniteThirty

/-! Degree 34 follows from degree 30, the annotated cuts, and the
compact diagrams built out of elementary signed squares. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2400000

theorem source_three : finiteSource 24 = enlarged 7 1 2 (by decide) (by decide) := by
  let β := enlarged 7 1 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 7 1 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 9 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 24).rowLens = finiteSourceRows 24 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 24, 0 < i)
  change finiteSource 24 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 24).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 7 1 2 from funext col]
  rfl


def CoveredThree : Prop := ∀ x y : ℕ, 5 ≤ x → x ≤ 16 → y ≤ x → 0 < y → x ≤ max 2 y+3 →
    ∃ hs, checked3 x y hs = true

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_34 {μ : YoungDiagram} (t : Tableau 34 μ) (H : CoveredThree) (base : Compact)
    (height : 7 ≤ μ.colLen 0) (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+3) :
    Both (finiteSource 24) μ := by
  have area : μ.card = 34 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 16 := by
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
  have second := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  obtain ⟨hs,ok⟩ := H _ _ wide small (μ.rowLen_anti _ _ (by decide)) second thin
  obtain ⟨q,hit⟩ := scan_sound ok (suffix_mem area height rows)
  unfold pass3 at hit
  split at hit
  · apply Twist.Frame.transfer Twist.valid34.2.1 area height rows (by omega)
    · change 2 < ColumnLR.slimA (μ.rowLen 0)
      rw [ColumnLR.slimA,ite_eq_right (by omega : μ.rowLen 0 ≠ 2)]
      decide
    exact Or.inl (rank3_sound wide hit)
  have F : candidate 7 1 1 = finiteSource 24 :=
    (candidate_eq_enlarged 7 1 1 (by decide)).trans source_three.symm
  have C : (candidate 7 1 1).card = 34 := by rw [F];exact finiteSource_card 24
  split at hit
  · have cut := of_decide_eq_true hit
    rw [←rows] at cut
    rw [←F]
    exact check_sound le_rfl rfl (by decide) (canonicalTableau _ C) t cut
  split at hit
  · have cut := of_decide_eq_true hit
    rw [←rows] at cut
    rw [←F]
    exact paired_sound (canonicalTableau _ C) t cut
  split at hit
  · obtain ⟨W,len,G⟩ := of_decide_eq_true hit
    rw [←rows,readRow_rowLens] at G
    have low := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (show 1 < μ.rowLen 1 from W))
    have Z : μ.colLen 1 = 2 := by
      by_contra! h
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 1))
      omega
    have K := congrArg List.length rows
    simp only [length_rowLens,List.length_cons] at K
    exact tip t Z height (by omega)
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows,readRow_rowLens,readRow_rowLens] at P
    exact three_shift area (by omega) wide P
  have P := of_decide_eq_true hit
  rw [←rows] at P
  exact listed_sound base P

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_34 (H : CoveredThree) (base : Compact) {μ : YoungDiagram} (t : Tableau 34 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 18) :
    Both (finiteSource 24) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 18 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 18 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 18 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 18 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=24) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩

  rw [show stripGap 18 = 4 by decide +kernel] at bound
  exact realize_34 t H base h (by omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_three (H : CoveredThree) (base : Compact) (a : Tableau 34 (finiteSource 24)) : OptimalSplitSource a := by
  refine strip_step 18 (degree_30_optimal _) ?_ a
  intro b μ t req height bound
  have R := narrow_34 H base t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_three
end
end KiwiLean.S0047.FiniteCore.Seven
