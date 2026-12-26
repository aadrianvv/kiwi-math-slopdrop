import KiwiLean.S0047.FiniteTwinAnchor
import KiwiLean.S0047.FiniteFortyTwo
import KiwiLean.S0047.FiniteFourMiddle
import KiwiLean.S0047.FiniteFourHigh
import KiwiLean.S0047.FiniteFourLow
import KiwiLean.S0047.FiniteFourShift
import KiwiLean.S0047.FinitePiece44Batch

/-! At degree 44 the tall targets are covered by clipping or a marked
band. Shorter diagrams use a finite list of binary decompositions. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source_four : finiteSource 34 = enlarged 8 1 3 (by decide) (by decide) := by
  let β := enlarged 8 1 3 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 8 1 3 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 11 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 34).rowLens = finiteSourceRows 34 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 34, 0 < i)
  change finiteSource 34 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 34).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 8 1 3 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_44 {μ : YoungDiagram} (t : Tableau 44 μ) (H : Carve μ 4) :
    Both (finiteSource 34) μ := by
  have F : candidate 8 1 2 = finiteSource 34 :=
    (candidate_eq_enlarged 8 1 2 (by decide)).trans source_four.symm
  have C : (candidate 8 1 2).card = 44 := by rw [F];exact finiteSource_card 34
  rw [←F]
  obtain ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩ := H
  exact anchor_twin (r:=4) rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit

open Pieces.FortyFour
attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_44 (good : ∀ a ∈ library, Pieces.Tile.Valid a) (cover : Covered)
    {μ : YoungDiagram} (t : Tableau 44 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 28) :
    Both (finiteSource 34) μ := by
  have area : μ.card = 44 := by simpa using (Fintype.card_congr t).symm
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 28 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 28 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 28 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 28 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=34) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 5 ≤ μ.rowLen 0 := by omega

  have thin : μ.rowLen 0 ≤ μ.rowLen 1+1 := by
    rw [show stripGap 28 = 2 by decide +kernel] at bound
    omega
  by_cases small : rowPrefix μ 4 ≤ 17
  · exact low area h fit thin small
  by_cases excess : 27 ≤ μ.colLen 0+μ.colLen 1 ∨ 11 ≤ μ.colLen 2
  · exact tall area fit thin excess
  by_cases shift : μ.rowLen 3+2 ≤ μ.rowLen 2
  · have := μ.rowLen_anti 0 1 (by decide)
    have := μ.rowLen_anti 1 2 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
    exact three_shift area (by omega) (by omega) shift
  by_cases gap : μ.rowLen 2+4 ≤ μ.rowLen 1
  · have := μ.rowLen_anti 2 3 (by decide)
    have := μ.rowLen_anti 0 1 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at small
    exact two_shift area (by omega) (by omega) gap
  by_cases lower : μ.colLen 0 ≤ 10
  · exact Pieces.FortyFour.small good cover area h lower fit thin (by omega) (by omega)
  by_cases band : 19 ≤ μ.colLen 0+μ.colLen 1 ∧ 6 ≤ μ.colLen 2
  · exact middle area fit thin (by omega) (by omega) (by omega) band.1 band.2
  exact realize_44 t (high area (by omega) fit thin (by omega) (by omega) (by omega) (by omega))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_44_of_cover (good : ∀ a ∈ library, Pieces.Tile.Valid a) (cover : Covered)
    (a : Tableau 44 (finiteSource 34)) : OptimalSplitSource a := by
  refine strip_step 28 (degree_42_optimal _) ?_ a
  intro b μ t req height bound
  have H := narrow_44 good cover t req height bound
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_44_of_cover
end
end KiwiLean.S0047.FiniteCore.Eight.Four
