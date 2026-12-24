import KiwiLean.R403ProjectionAngle
import KiwiLean.R403Bump
import KiwiLean.R403BumpSynthesis

/-!
# R403: physical angle from an exponential Riesz basis

This theorem starts at the exponential synthesis isomorphism itself.
It constructs the physical Paley–Wiener and bump embeddings and proves
that their range projections have operator-norm distance less than one.
No dynamical system, moment law or comparison inequality is an input.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal lp ComplexInnerProductSpace Classical Real
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {K : Set E} {t : ι → E} {b : E → ℂ}

namespace Band

lemma compact_multiplier (hK : IsCompact K) {m : E → ℂ} (hm : Continuous m)
    (hn : ∀ x ∈ K, m x ≠ 0) :
    ∃ L : Lp ℂ 2 (volume.restrict (interior K)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (interior K)),
      ∀ f, ∀ᵐ x ∂volume.restrict (interior K), L f x = m x * f x := by
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨D, hd⟩ := hK.exists_bound_of_continuousOn (hm.continuousOn.inv₀ hn)
  have he : ∀ᵐ x ∂volume.restrict (interior K), x ∈ K :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ h ↦ interior_subset h
  exact invertible_multiplier hm.measurable (he.mono hn) (he.mono hc) (he.mono hd)

/-- The cross map factors as exponential synthesis followed by the
invertible restriction of multiplication by the bump transform. -/
theorem invertible_cross (hK : IsCompact K)
    {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict (interior K))}
    (hS : Synthesizes S.toContinuousLinearMap t)
    {I : Lp ℂ 2 (volume.restrict (interior K)) →ₗᵢ[ℂ] Lp (α := E) ℂ 2}
    (hi : ∀ (g : Lp (α := E) ℂ 2) (a : E → ℂ), Integrable a → ⇑g =ᵐ[volume] a →
      ⇑(adj I.toContinuousLinearMap g) =ᵐ[volume.restrict (interior K)] 𝓕 a)
    {J : ℓ²(ι, ℂ) →ₗᵢ[ℂ] Lp (α := E) ℂ 2}
    (hj : ∀ i, ⇑(J (impulse i)) =ᵐ[volume] moved b (t i))
    (hb : Integrable b) (hn : ∀ x ∈ K, 𝓕 b x ≠ 0) :
    ∃ L : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict (interior K)),
      adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap = L.toContinuousLinearMap := by
  obtain ⟨L, hl⟩ := compact_multiplier hK (Trace.classical_continuous hb) hn
  refine ⟨S.trans L, impulse_ext fun i ↦ ?_⟩
  apply Lp.ext
  change ⇑(adj I.toContinuousLinearMap (J (impulse i))) =ᵐ[volume.restrict (interior K)]
    ⇑(L (S (impulse i)))
  filter_upwards [hi _ _ (moved_integrable hb _) (hj i), hl (S (impulse i)), hS i]
    with x h₁ h₂ h₃
  change S (impulse i) x = _ at h₃
  rw [h₁, h₂, h₃, fourier_moved]

end Band

open Band Angle

/-- An exponential Riesz basis on the interior of a compact set supplies
a single continuous, compactly supported unit bump, all of its disjoint
translates and the strict physical angle between the two range projections.
The support radius is in physical space. -/
theorem HasExponentialBasis.physical_angle (hK : IsCompact K)
    (h : HasExponentialBasis (volume.restrict (interior K))) :
    ∃ (Λ : Set E) (S : ℓ²(Λ, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict (interior K)))
      (I : Lp ℂ 2 (volume.restrict (interior K)) →ₗᵢ[ℂ] Lp (α := E) ℂ 2)
      (J : ℓ²(Λ, ℂ) →ₗᵢ[ℂ] Lp (α := E) ℂ 2) (b : E → ℂ) (r : ℝ),
      Λ.Countable ∧ Synthesizes S.toContinuousLinearMap Subtype.val ∧
      0 < r ∧ (∀ i j : Λ, i ≠ j → r ≤ dist (i : E) (j : E)) ∧
      Continuous b ∧ HasCompactSupport b ∧ (eLpNorm b 2 volume).toReal = 1 ∧
      (∀ v, (2 * π)⁻¹ * r / 2 ≤ ‖v‖ → b v = 0) ∧ (∀ x ∈ K, 𝓕 b x ≠ 0) ∧
      (∀ f, ⇑(𝓕 (I f) : Lp (α := E) ℂ 2) =ᵐ[volume] (interior K).indicator ⇑f) ∧
      (∀ i, ⇑(J (impulse i)) =ᵐ[volume] moved b (i : E)) ∧
      ‖imageProjection I - imageProjection J‖ < 1 := by
  have : IsFiniteMeasure (volume.restrict (interior K)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono interior_subset).trans_lt hK.measure_lt_top).ne
  obtain ⟨Λ, hΛ, S, hs⟩ := h
  have hS : Synthesizes S.toContinuousLinearMap Subtype.val := hs
  obtain ⟨r, hr, ht⟩ := hS.separated
  obtain ⟨I, hi, hi'⟩ := physical (isOpen_interior (s := K)).measurableSet
  obtain ⟨b, hc, hcomp, hu, hz, hn⟩ :=
    unit_tent hK (show 0 < (2 * π)⁻¹ * r / 2 by positivity)
  obtain ⟨J, hj⟩ := bump_synthesis ht (hc.memLp_of_hasCompactSupport hcomp) hu hz
  obtain ⟨L, hl⟩ := invertible_cross hK hS hi' hj (hc.integrable_of_hasCompactSupport hcomp) hn
  exact ⟨Λ, S, I, J, b, r, hΛ, hS, hr, ht, hc, hcomp, hu, hz, hn, hi, hj,
    angle_of_cross I J L hl⟩

#print axioms Band.invertible_cross
#print axioms HasExponentialBasis.physical_angle

end KiwiLean.R403
