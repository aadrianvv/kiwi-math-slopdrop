import KiwiLean.S0047.FiniteThirtyEight
import KiwiLean.S0047.FiniteEightThreeTall
import KiwiLean.S0047.FiniteEightThreeHigh
import KiwiLean.S0047.FiniteEightThreeLow
import KiwiLean.S0047.FiniteEightTwins
import KiwiLean.S0047.FiniteEightTips
import KiwiLean.S0047.FiniteEightThreeShift
import KiwiLean.S0047.FiniteEightShort

/-! The finite witness at degree 42 is the index-eight staircase with
three extra arm cells and their transposes. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 2000000

theorem source_three : finiteSource 32 = enlarged 8 1 2 (by decide) (by decide) := by
  let β := enlarged 8 1 2 (by decide) (by decide)
  have col (i : ℕ) : β.colLen i = enlargedHeight 8 1 2 i := enlarged_colLen ..
  have self : β.transpose = β := enlarged_self_transpose ..
  have r : β.rowLen 0 = 10 := by rw [←self,rowLen_transpose,col];rfl
  have E : (finiteSource 32).rowLens = finiteSourceRows 32 :=
    rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 32, 0 < i)
  change finiteSource 32 = β
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (finiteSource 32).rowLens = β.rowLens
  rw [E,←self,←true_columns,r]
  simp only [show β.colLen = enlargedHeight 8 1 2 from funext col]
  rfl

attribute [local irreducible] enlarged candidate finiteSource signedMultiplicity in
theorem realize_42 {μ : YoungDiagram} (t : Tableau 42 μ) (H : Carve μ 3 ∨ SixCarve μ 3 ∨ TwinCarve μ 3) :
    Both (finiteSource 32) μ := by
  have F : candidate 8 1 1 = finiteSource 32 :=
    (candidate_eq_enlarged 8 1 1 (by decide)).trans source_three.symm
  have C : (candidate 8 1 1).card = 42 := by rw [F];exact finiteSource_card 32
  rw [←F]
  rcases H with ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩|
    ⟨d,L,v,du,dp,target,reg,clear,rows,base,limit⟩|⟨d,L,v,du,dp,target,reg,clear,rows,base,limit,path⟩
  · exact anchor (r:=3) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
      target reg clear v rows base limit
  · exact anchor_six (r:=3) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
      target reg clear v rows base limit
  exact twins (r:=3) le_rfl rfl (by decide) du dp (canonicalTableau _ C) t L
    target reg clear v rows base limit path


attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_42 {μ : YoungDiagram} (t : Tableau 42 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 26) :
    Both (finiteSource 32) μ := by
  have area : μ.card = 42 := by simpa using (Fintype.card_congr t).symm
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 26 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 26 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 26 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 26 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega
  by_cases short : μ.rowLen 0 ≤ 4
  · have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
    have m := μ.rowLen_anti 0 2 (by decide)
    exact Twist.narrow (i:=32) (by decide) (by decide) (by decide) t h
      (by unfold ExteriorRequired at req;omega) ⟨short,Or.inl (by decide)⟩
  have fit : 5 ≤ μ.rowLen 0 := by omega

  by_cases hook : μ.rowLen 1 ≤ 1
  · have one := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
    have X : μ.rowLen 0 = 5 := by
      rw [show stripGap 26 = 4 by decide +kernel] at bound
      omega
    apply Twist.Scheme.signed Twist.valid42 area h (by omega)
    obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    change Twist.Scheme.Hit Twist.table42 (μ.rowLen 0::μ.rowLen 1::_)
    rw [X,show μ.rowLen 1 = 1 by omega]
    exact Or.inr (Or.inl (by decide +kernel : Twist.table42.Accepts 5 1))
  have thin : μ.rowLen 0 ≤ μ.rowLen 1+3 := by
    rw [show stripGap 26 = 4 by decide +kernel] at bound
    omega
  by_cases small : μ.colLen 0 ≤ 9
  · have side : 2 ≤ μ.colLen 1 :=
      (nine_room area small fit thin).1.trans (μ.colLen_anti _ _ (by decide))
    by_cases edge : μ.colLen 1 = 2
    · exact tip t edge h small
    by_cases shift : μ.rowLen 3+2 ≤ μ.rowLen 2
    · exact three_shift area (by omega) fit shift
    exact realize_42 t (Or.inr (short_choice area h small fit thin (by omega) (by omega)))
  by_cases excess : 28 ≤ μ.colLen 0+μ.colLen 1 ∨ 31 ≤ μ.colLen 0+μ.colLen 1+μ.colLen 2
  · exact large_three area fit thin excess
  by_cases low : rowPrefix μ 4 ≤ 19
  · exact low_three area h fit thin low
  rcases high_three area (by omega) fit thin (by omega) (by omega) (by omega) with R|R
  · exact realize_42 t (Or.inl R)
  exact realize_42 t (Or.inr (Or.inl R))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem degree_42_optimal (a : Tableau 42 (finiteSource 32)) : OptimalSplitSource a := by
  refine strip_step 26 (degree_38_optimal _) ?_ a
  intro b μ t req height bound
  have H := narrow_42 t req height bound
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

#print axioms degree_42_optimal
end
end KiwiLean.S0047.FiniteCore.Eight
