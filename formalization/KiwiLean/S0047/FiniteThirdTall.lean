import KiwiLean.S0047.FiniteThirdMixedWidth
import KiwiLean.S0047.FiniteAtlasSix

/-! All remaining active finite targets have at least four boxes
outside their first column. -/
namespace KiwiLean.S0047.FiniteCore
open OAI.Saxl CriticalHook YoungDiagram Shape
noncomputable section

theorem finite_third_tall {i : Fin 55} (h : 13 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (req : ExteriorRequired μ)
    (tall : i.val+7 ≤ μ.colLen 0) : Both (finiteSource i) μ := by
  by_cases top : i.val+8 ≤ μ.colLen 0
  · exact finite_pair_tall (by omega : 12 ≤ i.val) t req top
  by_cases wide : 4 ≤ μ.rowLen 0
  · exact finite_third_hook h t wide tall
  by_cases thin : μ.rowLen 0 ≤ 2
  · exact finite_third_width h t thin (by omega)
  exact finite_third_mixed h t (by omega) (by omega)

def FourOffResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 6 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem six_of_four_off {k : ℕ} (start : 12 ≤ k) (rest : FourOffResidual k) : SixResidual k := by
  intro s hi active a μ t req height tall thin small noShift noRect
  by_cases high : (stripIndex s).val+7 ≤ μ.colLen 0
  · have H := finite_third_tall (by omega : 13 ≤ (stripIndex s).val) t req high
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  exact rest s hi active a t req height (by omega) thin small noShift noRect

theorem from_four_off_twenty_three (rest : FourOffResidual 13) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_six_twenty_three (six_of_four_off (by decide) rest) n hn

#print axioms finite_third_tall
#print axioms from_four_off_twenty_three
end
end KiwiLean.S0047.FiniteCore
