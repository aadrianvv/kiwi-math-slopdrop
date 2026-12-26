import KiwiLean.S0047.FiniteTripleActual
import KiwiLean.S0047.FiniteAtlasRemaining

/-! The finite induction now omits three-row targets at degree
32 and in every degree 34 through 64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram

def DeepInterior (i : Fin 55) (g : ℕ) : Prop :=
  ∀ (a : Tableau (i.val+10) (finiteSource i)) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ), ExteriorRequired μ → 3 ≤ μ.colLen 0 →
    (TripleIndex i → 4 ≤ μ.colLen 0) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+g →
    (∀ s : Fin 23, triIndex s = i → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap s) →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

def DeepRemaining (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    DeepInterior (stripIndex s) (stripGap s)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem remaining_of_deep {k : ℕ} (h : DeepRemaining k) : Remaining k := by
  intro s hi active a μ t req height thin small
  by_cases deep : TripleIndex (stripIndex s) → 4 ≤ μ.colLen 0
  · exact h s hi active a t req height deep thin small
  push Not at deep
  have B := triple_actual s deep.1 t (by omega) thin
  exact ⟨(B true).2 _ _ t,(B false).2 _ _ t⟩

theorem from_deep_nineteen (rest : DeepRemaining 9) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_nineteen (remaining_of_deep rest) n hn

#print axioms remaining_of_deep
#print axioms from_deep_nineteen
end
end KiwiLean.S0047.FiniteCore
