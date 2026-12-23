import KiwiLean.R404.Dec23ReferenceEvents
import KiwiLean.R404.TriangularSubcriticalLargeTail
import KiwiLean.R404.TriangularSupercriticalLargeTail
/-! Genuine finite outer-tail laws at the characteristic scale. These
unchanged declarations require no continuum volume density or joint
derivative profile. The original complete module reexports each of them. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal Topology
structure FiniteRadiusAt (p : Set.Icc (0:ℝ) 1) (T A B c : ℝ) : Prop where
  arm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ T →
    (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent)
  outer : ∀ u : ℝ, T ≤ u →
    (siteLaw p).real (terminalShell clusterRadius u) ≤
      B*T^(-armExponent)*Real.exp (-(c*(u/T)))

def ReferenceRectangleInputs : Prop :=
  ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
    ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 →
      SubcriticalTailInputs p (referenceRadius p) A B c ∨
      SupercriticalTailInputs p (referenceRadius p) A B c

theorem reference_tails_of_rectangle (h : ReferenceRectangleInputs) :
    ∃ K C c : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 < c ∧
     ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 → FiniteRadiusAt p (referenceRadius p) K C c := by
  obtain ⟨A,B,c,hA,hB,hc,h⟩ := h
  let C₀ := subcriticalLargeTailConstant A B c
  let C₁ := supercriticalLargeTailConstant A B c
  have hc₀ : 0 ≤ C₀ := (by positivity : 0 ≤ (8:ℝ)^armExponent*Real.exp c).trans (le_max_right _ _)
  refine ⟨A,max C₀ C₁,c/8,hA,hc₀.trans (le_max_left _ _),by positivity,?_⟩
  intro p hp
  have hT := referenceRadius_ge_one p hp
  rcases h p hp with hSub | hSuper
  · refine ⟨?_,?_⟩
    · intro L hL hLT
      simpa only [origin_fullPlaneArm_eq_radius hL] using hSub.inner_arm L hL hLT
    · intro u hu
      exact (subcritical_large_finiteRadius_tail hT hu hA hB hc p hSub).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · refine ⟨?_,?_⟩
    · intro L hL hLT
      simpa only [origin_fullPlaneArm_eq_radius hL] using hSuper.inner_arm L hL hLT
    · intro u hu
      exact (supercritical_large_finiteRadius_tail hT hu hA hB hc p hSuper).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

#print axioms reference_tails_of_rectangle
end KiwiLean.R404.Triangular
end
