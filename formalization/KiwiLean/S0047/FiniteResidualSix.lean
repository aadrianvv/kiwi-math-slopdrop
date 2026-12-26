import KiwiLean.S0047.FinitePairTall
import KiwiLean.S0047.FiniteFiveLarge
import KiwiLean.S0047.FiniteFiveLow

/-! All remaining active finite targets have at least six rows
and at least three boxes outside their first column. Both previous
strip tests and all paired donor shifts still apply. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem five_boundary (s : Fin 49) (active : Active (stripIndex s))
    (start : 13 ≤ (stripIndex s).val) {μ : YoungDiagram}
    (t : Tableau ((stripIndex s).val+10) μ) (height : μ.colLen 0 = 5)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  by_cases large : 44 ≤ (stripIndex s).val+10
  · exact five_large s active large t height thin
  exact five_low s active (by omega) t height thin

def SixResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 6 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+7 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem shifted_of_six {k : ℕ} (start : 12 ≤ k) (rest : SixResidual k) : ShiftResidual k := by
  intro s hi active a μ t req height tall thin small noShift noRect
  have above : 13 ≤ (stripIndex s).val := by omega
  have low := tall above
  by_cases five : μ.colLen 0 = 5
  · have H := five_boundary s active above t five thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases high : (stripIndex s).val+8 ≤ μ.colLen 0
  · have H := finite_pair_tall (by omega : 12 ≤ (stripIndex s).val) t req high
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  exact rest s hi active a t req (by omega) (by omega) thin small noShift noRect

theorem from_six_twenty_two (rest : SixResidual 12) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shifted_twenty_two (shifted_of_six le_rfl rest) n hn

#print axioms five_boundary
#print axioms from_six_twenty_two
end
end KiwiLean.S0047.FiniteCore
