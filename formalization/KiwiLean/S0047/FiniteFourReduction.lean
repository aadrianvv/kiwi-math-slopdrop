import KiwiLean.S0047.FiniteTripleReduction
import KiwiLean.S0047.FiniteFourThirtyEight

/-! No boundary target of height at most four remains from 46 onward.
The same holds in each even degree from 38 to 44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

def HighInterior (i : Fin 55) (g : ℕ) : Prop :=
  ∀ (a : Tableau (i.val+10) (finiteSource i)) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ), ExteriorRequired μ → 3 ≤ μ.colLen 0 →
    (TripleIndex i → 4 ≤ μ.colLen 0) →
    (FourIndex i → 5 ≤ μ.colLen 0) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+g →
    (∀ s : Fin 23, triIndex s = i → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap s) →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

def HighRemaining (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    HighInterior (stripIndex s) (stripGap s)

attribute [local irreducible] finiteSource signedMultiplicity in
theorem deep_of_high {k : ℕ} (h : HighRemaining k) : DeepRemaining k := by
  intro s hi active a μ t req height deep thin small
  by_cases high : FourIndex (stripIndex s) → 5 ≤ μ.colLen 0
  · exact h s hi active a t req height deep high thin small
  push Not at high
  have H := deep (by unfold TripleIndex;unfold FourIndex at high;omega)
  have B : Both (finiteSource (stripIndex s)) μ := by
    by_cases special : stripIndex s = 28
    · rw [special] at t ⊢
      exact four_thirty_eight t (by omega)
    exact four_complete _ (by unfold FourCompleteIndex;unfold FourIndex at high;omega) t (by omega)
  exact ⟨(B true).2 _ _ t,(B false).2 _ _ t⟩

theorem from_high_nineteen (rest : HighRemaining 9) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_deep_nineteen (deep_of_high rest) n hn

#print axioms deep_of_high
#print axioms from_high_nineteen
end
end KiwiLean.S0047.FiniteCore
