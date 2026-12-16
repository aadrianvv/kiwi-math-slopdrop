import KiwiLean.R403TranslationPlane
import Mathlib.Analysis.Convex.Measure

/-!
# R403: preserving a projection gap under stationary averaging

We use quadratic forms, so the two input compression identities need
only be checked on the diagonal. Polarization recovers the *same*
constant in operator norm after taking limits.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A D : H →L[ℂ] H} {γ : ℝ}

lemma projection_diagonal (ha : IsStarProjection A) (x : H) :
    RCLike.re ⟪x, A x⟫ = ‖A x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ha.isSelfAdjoint.star_eq,
    ← mul_apply_eq_comp, ha.isIdempotentElem.eq]

lemma difference_diagonal (ha : IsStarProjection A) (hd : IsStarProjection D) (x : H) :
    RCLike.re ⟪x, (A - D) x⟫ = ‖A x‖ ^ 2 - ‖D x‖ ^ 2 := by
  rw [sub_apply, inner_sub_right, map_sub, projection_diagonal ha, projection_diagonal hd]

/-- Sharp quadratic-form criterion, with no loss from polarization. -/
theorem norm_le_of_diagonal (ha : IsSelfAdjoint A) (hγ : 0 ≤ γ)
    (h : ∀ x, |RCLike.re ⟪x, A x⟫| ≤ γ * ‖x‖ ^ 2) : ‖A‖ ≤ γ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hγ
  intro x
  by_cases hx : x = 0
  · simp [hx]
  by_cases hz : A x = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hγ (norm_nonneg _)
  have hp := norm_pos_iff.mpr hx
  have hp' := norm_pos_iff.mpr hz
  let c := ‖x‖ / ‖A x‖
  let y := (c : ℂ) • A x
  have hc : 0 ≤ c := (div_pos hp hp').le
  have hy : ‖y‖ = ‖x‖ := by
    unfold y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hp'.ne']
  have he : RCLike.re ⟪x, A y⟫ = RCLike.re ⟪y, A x⟫ := by
    have hh : ContinuousLinearMap.adjoint A = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ha.star_eq]
    rw [← hh, ContinuousLinearMap.adjoint_inner_right, hh, inner_re_symm]
  have hxy : RCLike.re ⟪y, A x⟫ = ‖x‖ * ‖A x‖ := by
    unfold y c
    rw [inner_smul_left, Complex.conj_ofReal]
    change Complex.re _ = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change _ * RCLike.re ⟪A x, A x⟫ = _
    rw [inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hp'.ne']
  have h₁ := (abs_le.mp (h (x + y))).2
  have h₂ := (abs_le.mp (h (x - y))).1
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hy, he, hxy] at h₁ h₂
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma energy_gap (ha : IsStarProjection A) (hd : IsStarProjection D)
    (hb : ‖A - D‖ ≤ γ) (x : H) :
    |‖A x‖ ^ 2 - ‖D x‖ ^ 2| ≤ γ * ‖x‖ ^ 2 := by
  rw [← difference_diagonal ha hd]
  refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc
    _ ≤ ‖x‖ * (γ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (((A - D).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- The diagonal version of Ortega-Cerdà's averaging estimate (5.14).
The normalized restriction is represented by a square-integrable field. -/
theorem averaged_gap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ha : IsStarProjection A) {Q : X → H →L[ℂ] H}
    (hd : ∀ᵐ ω ∂μ, IsStarProjection (Q ω)) (hb : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    {f : X → H} (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ)
    (ha' : Integrable (fun ω ↦ ‖A (f ω)‖ ^ 2) μ)
    (hd' : Integrable (fun ω ↦ ‖Q ω (f ω)‖ ^ 2) μ) :
    |(∫ ω, ‖A (f ω)‖ ^ 2 ∂μ) - ∫ ω, ‖Q ω (f ω)‖ ^ 2 ∂μ| ≤
      γ * ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [← integral_sub ha' hd', ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (ha'.sub hd').norm (hf.const_mul γ)
  filter_upwards [hd, hb] with ω h₁ h₂
  rw [Real.norm_eq_abs]
  exact energy_gap ha h₁ h₂ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Almost every parameter avoids the translated boundary for an arbitrary
finite spectral measure. -/
theorem ae_boundary {K : Set E} (hK : Convex ℝ K)
    (ν : Measure E) [ν.IsAddHaarMeasure] (σ : Measure E) [IsFiniteMeasure σ] :
    ∀ᵐ t ∂ν, ∀ᵐ θ ∂σ, t + θ ∉ frontier (interior K) := by
  have hm : MeasurableSet {z : E × E | z.1 + z.2 ∈ frontier (interior K)} :=
    isClosed_frontier.measurableSet.preimage (measurable_fst.add measurable_snd)
  apply (Measure.ae_ae_comm (p := fun t θ ↦ t + θ ∉ frontier (interior K)) hm.compl).mpr
  refine Eventually.of_forall fun θ ↦ ?_
  have h := hK.interior.addHaar_frontier ν
  have h' : ν {t | t + θ ∈ frontier (interior K)} = 0 := by
    rw [← h]
    exact measure_preimage_add_right ν θ _
  simpa [ae_iff] using h'

#print axioms norm_le_of_diagonal
#print axioms averaged_gap
#print axioms ae_boundary

end KiwiLean.R403.Transfer
