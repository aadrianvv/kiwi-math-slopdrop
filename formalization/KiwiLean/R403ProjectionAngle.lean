import KiwiLean.R403ProjectionTransfer

/-!
# R403: the physical projection angle from an invertible cross map

Two isometric embeddings I and J need not have the same source. If I*J
is invertible, then the projections II* and JJ* have distance strictly
below 1. This is the operator part of Ortega-Cerdà's angle argument.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Angle

local notation "adj" => ContinuousLinearMap.adjoint

variable {H F G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {P Q : H →L[ℂ] H} {c : ℝ}

lemma remainder_sq (hp : IsStarProjection P) (x : H) :
    ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), Transfer.projection_diagonal hp]
  ring

lemma residual_bound (hq : IsStarProjection Q)
    (hc : 0 ≤ c) (hb : ∀ x, c * ‖P x‖ ≤ ‖Q (P x)‖) (x : H) :
    ‖P x - Q (P x)‖ ^ 2 ≤ (1 - c ^ 2) * ‖P x‖ ^ 2 := by
  rw [remainder_sq hq]
  have h := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (hb x) 2
  rw [mul_pow] at h
  linarith

lemma complement_bound (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : ∀ x, c * ‖Q x‖ ≤ ‖P (Q x)‖)
    {z : H} (hz : P z = 0) : ‖Q z‖ ^ 2 ≤ (1 - c ^ 2) * ‖z‖ ^ 2 := by
  have hc₀ : 0 ≤ 1 - c ^ 2 := by nlinarith
  by_cases hn : Q z = 0
  · rw [hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hpz : ⟪z, P (Q z)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq, hz, inner_zero_left]
  have he : ‖Q z‖ ^ 2 ≤ ‖z‖ * ‖Q z - P (Q z)‖ := by
    have hu : RCLike.re ⟪z, Q z - P (Q z)⟫ = ‖Q z‖ ^ 2 := by
      rw [inner_sub_right, hpz, sub_zero, Transfer.projection_diagonal hq]
    rw [← hu]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have he' := pow_le_pow_left₀ (sq_nonneg _) he 2
  rw [mul_pow] at he'
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hn) 2)
  calc
    _ = (‖Q z‖ ^ 2) ^ 2 := (sq _).symm
    _ ≤ _ := he'
    _ ≤ ‖z‖ ^ 2 * ((1 - c ^ 2) * ‖Q z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (residual_bound hp hc hb z) (sq_nonneg _)
    _ = _ := by ring

/-- Two-sided lower bounds on the restricted projections imply the angle estimate. -/
theorem norm_sub_le (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : ∀ x, c * ‖P x‖ ≤ ‖Q (P x)‖)
    (hd : ∀ x, c * ‖Q x‖ ≤ ‖P (Q x)‖) :
    ‖P - Q‖ ≤ √(1 - c ^ 2) := by
  have hc₀ : 0 ≤ 1 - c ^ 2 := by nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have h₁ := residual_bound hq hc hb x
  have h₂ := complement_bound hp hq hc hc' hd (z := x - P x)
    (by rw [map_sub, ← mul_apply_eq_comp, hp.isIdempotentElem.eq, sub_self])
  have ho : ⟪P x - Q (P x), Q (x - P x)⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hq.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp (Q) (Q),
      hq.isIdempotentElem.eq, sub_self, inner_zero_left]
  have he : (P - Q) x = P x - Q (P x) - Q (x - P x) := by rw [sub_apply, map_sub]; abel
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he, mul_pow, Real.sq_sqrt hc₀, norm_sub_sq (𝕜 := ℂ), ho, map_zero]
  rw [remainder_sq hp] at h₂
  linarith

/-- Projection onto the image of an isometric embedding. -/
def imageProjection (J : F →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  J.toContinuousLinearMap ∘L adj J.toContinuousLinearMap

lemma imageProjection_star (J : F →ₗᵢ[ℂ] H) : IsStarProjection (imageProjection J) := by
  constructor
  · change imageProjection J * imageProjection J = imageProjection J
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp]
    unfold imageProjection
    simp only [ContinuousLinearMap.comp_apply]
    have he (z : F) : adj J.toContinuousLinearMap (J.toContinuousLinearMap z) = z := by
      change (adj J.toContinuousLinearMap ∘L J.toContinuousLinearMap) z = z
      rw [J.adjoint_comp_self]; rfl
    rw [he]
  · change star (imageProjection J) = imageProjection J
    rw [ContinuousLinearMap.star_eq_adjoint]
    unfold imageProjection
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

lemma image_bound (I : F →ₗᵢ[ℂ] H) (J : G →ₗᵢ[ℂ] H)
    (R : F →L[ℂ] G) (hr : R ∘L (adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap) = 1)
    (x : H) : (1 + ‖R‖)⁻¹ * ‖imageProjection J x‖ ≤
      ‖imageProjection I (imageProjection J x)‖ := by
  let z := adj J.toContinuousLinearMap x
  let y := adj I.toContinuousLinearMap (J z)
  have he : R y = z := by
    change (R ∘L (adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap)) z = z
    rw [hr]; rfl
  change _ * ‖J z‖ ≤ ‖I y‖
  rw [I.norm_map, J.norm_map, inv_mul_le_iff₀ (by positivity)]
  have hu := R.le_opNorm y
  rw [he] at hu
  nlinarith [norm_nonneg y]

theorem angle_of_cross (I : F →ₗᵢ[ℂ] H) (J : G →ₗᵢ[ℂ] H)
    (L : G ≃L[ℂ] F)
    (hl : adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap = L.toContinuousLinearMap) :
    ‖imageProjection I - imageProjection J‖ < 1 := by
  let R := L.symm.toContinuousLinearMap
  have hr : R ∘L (adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap) = 1 := by
    rw [hl]
    exact ContinuousLinearMap.ext fun z ↦ L.symm_apply_apply z
  have hs : (adj I.toContinuousLinearMap ∘L J.toContinuousLinearMap) ∘L R = 1 := by
    rw [hl]
    exact ContinuousLinearMap.ext fun z ↦ L.apply_symm_apply z
  have ha : adj R ∘L (adj J.toContinuousLinearMap ∘L I.toContinuousLinearMap) = 1 := by
    have he := congrArg (fun U : F →L[ℂ] F ↦ adj U) hs
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id] using he
  let c := (1 + ‖R‖)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg R])
  have h₂ := image_bound J I _ ha
  rw [LinearIsometryEquiv.norm_map] at h₂
  apply lt_of_le_of_lt (norm_sub_le (imageProjection_star I) (imageProjection_star J)
    hc.le h₁ h₂ (image_bound I J R hr))
  have h₃ : 0 ≤ 1 - c ^ 2 := by nlinarith
  nlinarith [Real.sq_sqrt h₃, Real.sqrt_nonneg (1 - c ^ 2)]

#print axioms norm_sub_le
#print axioms angle_of_cross

end KiwiLean.R403.Angle
