import KiwiLean.S0047.FiniteSevenPeak

namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape
set_option maxHeartbeats 500000

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem check_sound {n b δ r : ℕ} (de : δ ≤ 1) (er : r = 2*b+δ) (rp : 0 < r)
    (T : Tableau n (candidate 7 b δ)) {μ : YoungDiagram} (V : Tableau n μ)
    {d h : ℕ} {L : List (ℕ×ℕ)} (H : Check r μ.rowLens d h L) :
    Both (candidate 7 b δ) μ := by
  unfold Check at H
  dsimp only at H
  obtain ⟨du,dp,target,rows,peak,third,wide,other,skip,band,mass,limit⟩ := H
  refine anchor de er rp du dp T V L ?_ ?_ ?_ (L.map Prod.snd).tail ?_ mass limit
  · apply YoungDiagram.equivListRowLens.injective
    apply Subtype.ext
    change (columnShape (total L)).rowLens = μ.rowLens
    rw [profile_eq target,rows]
  · unfold Cut.RegularCyclicShape
    refine ⟨mem_iff_lt_rowLen.mpr ?_,mem_iff_lt_rowLen.mpr ?_,?_⟩
    · rw [inn,columnShape_rowLen];exact third
    · rw [inn,columnShape_rowLen];exact wide
    rcases other with P|P
    · left
      apply mem_iff_lt_rowLen.mpr
      rw [inn,columnShape_rowLen]
      exact P
    right
    rw [inn,columnShape_rowLen]
    exact P
  · rw [inn,profile_eq peak]
    exact skip
  exact congrArg columnShape band

#print axioms check_sound
end
end KiwiLean.S0047.FiniteCore.Seven
