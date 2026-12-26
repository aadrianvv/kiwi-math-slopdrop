import KiwiLean.S0047.FiniteAtlasHigh
import KiwiLean.S0047.FiniteTripleComplete
import KiwiLean.S0047.FiniteFourEarly
import KiwiLean.S0047.FiniteFourLower

/-! All active degrees from 23 have no remaining label of height at
most four. For every larger label the first-row and triangular strip
tests remain available. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_boundary (s : Fin 49) (active : Active (stripIndex s))
    (start : 13 ≤ (stripIndex s).val) {μ : YoungDiagram}
    (t : Tableau ((stripIndex s).val+10) μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  by_cases full : FourCompleteIndex (stripIndex s)
  · exact four_complete _ full t height
  by_cases special : stripIndex s = 28
  · rw [special] at t ⊢
    exact four_thirty_eight t height
  by_cases early : EarlyFour ((stripIndex s).val+10)
  · exact four_early s early t height thin
  apply four_lower_indices s _ t height thin
  unfold EarlyFour at early
  unfold FourCompleteIndex at full
  unfold Active at active
  omega

def TallInterior (i : Fin 55) (g : ℕ) : Prop :=
  ∀ (a : Tableau (i.val+10) (finiteSource i)) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ), ExteriorRequired μ → 3 ≤ μ.colLen 0 →
    (13 ≤ i.val → 5 ≤ μ.colLen 0) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+g →
    (∀ s : Fin 23, triIndex s = i → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap s) →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

def TallRemaining (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    TallInterior (stripIndex s) (stripGap s)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem high_of_tall {k : ℕ} (h : TallRemaining k) : HighRemaining k := by
  intro s hi active a μ t req height _ _ thin small
  by_cases tall : 13 ≤ (stripIndex s).val → 5 ≤ μ.colLen 0
  · exact h s hi active a t req height tall thin small
  push Not at tall
  have B : Both (finiteSource (stripIndex s)) μ := by
    by_cases three : μ.colLen 0 = 3
    · exact triple_complete s tall.1 t three thin
    exact four_boundary s active tall.1 t (by omega) thin
  exact ⟨(B true).2 _ _ t,(B false).2 _ _ t⟩

theorem from_tall_twenty_one (rest : TallRemaining 11) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_high_twenty_one (high_of_tall rest) n hn

#print axioms four_boundary
#print axioms from_tall_twenty_one
end
end KiwiLean.S0047.FiniteCore
