import KiwiLean.R404.Dec24ReferenceRectangleCore

/-! The finite-radius input used by the vague limit. A critical root-arm
bound and reference rectangles yield common constants for every parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory
open scoped Real

/-- Ordinary small-scale arm or rectangle estimates, in the exact
published lattice geometry. One of the three alternatives is
supplied at each parameter. -/
def FiniteRadiusPowerInputs (p : Set.Icc (0:ℝ) 1) (A B c : ℝ) : Prop :=
  (∀ L : ℕ, 0 < L → (siteLaw p).real (fullPlaneArm 0 L) ≤ A*(L:ℝ)^(-armExponent)) ∨
  ∃ T ≥ 1, SubcriticalTailInputs p T A B c ∨ SupercriticalTailInputs p T A B c


theorem finiteRadiusPowerInputs_of_rectangles
    (H : ReferenceRectangleInputs) {K : ℝ} (_hK : 0 ≤ K)
    (crit : ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) = 1/2 → ∀ L : ℕ, 0 < L →
      (siteLaw p).real (fullPlaneArm 0 L) ≤ K*(L:ℝ)^(-armExponent)) :
    ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
      ∀ p : Set.Icc (0:ℝ) 1, FiniteRadiusPowerInputs p A B c := by
  obtain ⟨A,B,c,hA,hB,hc,h⟩ := H
  refine ⟨max A K,B,c,hA.trans (le_max_left _ _),hB,hc,?_⟩
  intro p
  have grow (L : ℕ) {k : ℝ} (hk : k≤max A K) :
      k*(L:ℝ)^(-armExponent) ≤ max A K*(L:ℝ)^(-armExponent) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  by_cases hp : (p:ℝ)=1/2
  · exact Or.inl fun L hL => (crit p hp L hL).trans (grow L (le_max_right _ _))
  · refine Or.inr ⟨referenceRadius p,referenceRadius_ge_one p hp,?_⟩
    rcases h p hp with hSub | hSuper
    · exact Or.inl ⟨fun L hL hR => (hSub.inner_arm L hL hR).trans (grow L (le_max_left _ _)),hSub.rectangle⟩
    · exact Or.inr ⟨fun L hL hR => (hSuper.inner_arm L hL hR).trans (grow L (le_max_left _ _)),hSuper.closed_rectangle⟩
#print axioms finiteRadiusPowerInputs_of_rectangles
end KiwiLean.R404.Triangular
end
