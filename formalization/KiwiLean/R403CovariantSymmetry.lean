import KiwiLean.R403CovariantPlanes
import KiwiLean.R403Symmetry

/-! # R403: centrally symmetric polytopes from the stationary comparison

The §4 covariant plane data are explicit hypotheses. This is the
geometric conclusion of the necessity argument, not yet a construction
of those data from a Riesz basis.
-/
set_option autoImplicit false

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace

namespace KiwiLean.R403

universe w

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H]
    {F : (E →L[ℝ] ℝ) → Type*} [∀ f, NormedAddCommGroup (F f)]
    [∀ f, InnerProductSpace ℂ (F f)] [∀ f, CompleteSpace (F f)]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

theorem polytope_symmetry_of_covariance
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type w} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      Nonempty (S.CovariantPlane K P M (F f))) :
    (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K := by
  have hV := polytope_of_stationary ν hK hc ho hP hatom hM
    (fun z x ↦ by rw [← mul_apply_eq_comp, (hproj z).isIdempotentElem.eq]) hγ hlt hcmp
  exact ⟨hV,centrallySymmetric_of_balancedSections hc hK ho hV
    (balanced_sections_of_covariance ν hK hc ho hP hself hatom hM hproj hγ hlt hcmp hsys)⟩

end KiwiLean.R403
