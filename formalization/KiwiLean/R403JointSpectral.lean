import KiwiLean.R403CyclicJoint
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The joint spectral theorem from scalar Bochner measures

For each vector x choose a cyclic isometry Uₓ sending χ_y to T(y)x.
For a Borel set A put P(A)x = Uₓ 1_A. Additivity follows by comparing
three cyclic models on the sum of their scalar measures and using
density of the characters there. No measurable choice in x is needed.
The diagonal identity P(A) = P(A)* P(A) simultaneously gives
self-adjointness and idempotence.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : E → H →L[ℂ] H}

namespace Joint

variable {σ : H → Measure E} [∀ x, IsFiniteMeasure (σ x)]
    {U : ∀ x, Lp ℂ 2 (σ x) →ₗᵢ[ℂ] H}
    (hu : ∀ x y, U x (chiLp (σ x) y) = T y x)
    {A : Set E}

include hu in
private theorem cut_add (hA : MeasurableSet A) (x z : H) :
    U (x+z) (mask (σ (x+z)) hA) = U x (mask (σ x) hA) + U z (mask (σ z) hA) := by
  let ν := σ x + σ z + σ (x+z)
  obtain ⟨R, hr, hr'⟩ := common_model (show σ (x+z) ≤ ν from Measure.le_add_left le_rfl) (U _)
  obtain ⟨P, hp, hp'⟩ := common_model
    (show σ x ≤ ν from Measure.le_add_right (Measure.le_add_right le_rfl)) (U _)
  obtain ⟨Q, hq, hq'⟩ := common_model
    (show σ z ≤ ν from Measure.le_add_right (Measure.le_add_left le_rfl)) (U _)
  have he : R = P + Q := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (chi_dense ν)) ?_
    rintro _ ⟨y, rfl⟩
    rw [add_apply, hr, hp, hq, hu, hu, hu, map_add]
  rw [← hr' hA, ← hp' hA, ← hq' hA, he, add_apply]

include hu in
private theorem cut_smul (hA : MeasurableSet A) (a : ℂ) (x : H) :
    U (a • x) (mask (σ (a • x)) hA) = a • U x (mask (σ x) hA) := by
  let ν := σ x + σ (a • x)
  obtain ⟨R, hr, hr'⟩ := common_model (show σ (a • x) ≤ ν from Measure.le_add_left le_rfl) (U _)
  obtain ⟨P, hp, hp'⟩ := common_model (show σ x ≤ ν from Measure.le_add_right le_rfl) (U _)
  have he : R = a • P := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (chi_dense ν)) ?_
    rintro _ ⟨y, rfl⟩
    rw [smul_apply, hr, hp, hu, hu, map_smul]
  rw [← hr' hA, ← hp' hA, he, smul_apply]

omit [FiniteDimensional ℝ E] in
include hu in
private theorem cut_diag (h0 : T 0 = 1) (hA : MeasurableSet A) (x : H) :
    ⟪U x (mask (σ x) hA), x⟫ = ⟪U x (mask (σ x) hA), U x (mask (σ x) hA)⟫ := by
  have he := hu x 0
  rw [h0] at he
  change U x (chiLp (σ x) 0) = x at he
  calc
    _ = ⟪U x (mask (σ x) hA), U x (chiLp (σ x) 0)⟫ := by rw [he]
    _ = _ := by rw [(U x).inner_map_map, (U x).inner_map_map, mask_zero]

omit [FiniteDimensional ℝ E] in
include hu in
private theorem cut_bound (h0 : T 0 = 1) (hA : MeasurableSet A) (x : H) :
    ‖U x (mask (σ x) hA)‖ ≤ 1 * ‖x‖ := by
  let u := U x (mask (σ x) hA)
  have he : ⟪u,x⟫ = ⟪u,u⟫ := cut_diag hu h0 hA x
  have hb : ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖x‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℂ) u x
    rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at hh
    exact hh
  rw [one_mul]
  rcases (norm_nonneg u).eq_or_lt with h | h
  · exact h.ge.trans (norm_nonneg x)
  · exact (mul_le_mul_iff_right₀ h).mp hb

private theorem projection_diag [CompleteSpace H] (P : H →L[ℂ] H)
    (h : ∀ x, ⟪P x,x⟫ = ⟪P x,P x⟫) : IsStarProjection P := by
  have he : P = star P * P := by
    let B := P - star P * P
    have hh : B.toLinearMap = 0 := by
      apply (inner_map_self_eq_zero _).mp
      intro x
      change ⟪(P - star P * P) x, x⟫ = 0
      rw [sub_apply, inner_sub_left, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, h, sub_self]
    ext x
    exact sub_eq_zero.mp (LinearMap.congr_fun hh x)
  have hs : star P = P := by
    calc
      _ = star (star P * P) := congrArg star he
      _ = _ := by rw [star_mul, star_star, ← he]
  exact ⟨by rw [hs] at he; exact he.symm, hs⟩

include hu in
theorem projection [CompleteSpace H] (h0 : T 0 = 1) (hA : MeasurableSet A) :
    ∃ P : H →L[ℂ] H, IsStarProjection P ∧ ∀ x, ((σ x) A).toReal = ‖P x‖ ^ 2 := by
  let Q : H →ₗ[ℂ] H := {
    toFun := fun x => U x (mask (σ x) hA)
    map_add' := cut_add hu hA
    map_smul' := cut_smul hu hA }
  let P := Q.mkContinuous 1 (cut_bound hu h0 hA)
  refine ⟨P, projection_diag P (cut_diag hu h0 hA), fun x => ?_⟩
  have he : ⟪P x, P x⟫ = (↑((σ x).real A) : ℂ) :=
    ((U x).inner_map_map _ _).trans (mask_self (σ x) hA)
  have hh := congrArg (RCLike.re : ℂ → ℝ) he
  rw [inner_self_eq_norm_sq] at hh
  exact hh.symm

end Joint

/-- Scalar Bochner measures suffice for simultaneous Borel projections.
Neither a projection-valued measure nor a spectral calculus is assumed. -/
theorem joint_spectral_of_scalar [CompleteSpace H] (h0 : T 0 = 1)
    (hT : ∀ y z, T (y+z) = T y * T z) (hi : ∀ y x, ‖T y x‖ = ‖x‖)
    (hm : ∀ x, ∃ σ : Measure E, IsFiniteMeasure σ ∧ ∀ y, charFun σ y = ⟪x, T y x⟫) :
    ∃ P : Set E → H →L[ℂ] H,
      (∀ B, MeasurableSet B → IsStarProjection (P B)) ∧ HasMoments P T := by
  choose σ hf hs using hm
  let : ∀ x, IsFiniteMeasure (σ x) := hf
  choose U hu using fun x => Joint.cyclic_model hT hi (hs x)
  have hall (B : Set E) : ∃ P : H →L[ℂ] H, MeasurableSet B →
      IsStarProjection P ∧ ∀ x, ((σ x) B).toReal = ‖P x‖ ^ 2 := by
    by_cases h : MeasurableSet B
    · obtain ⟨P, hp⟩ := Joint.projection hu h0 h
      exact ⟨P, fun _ => hp⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose P hp using hall
  exact ⟨P, fun B hB => (hp B hB).1,
    fun x => ⟨σ x, hf x, fun B hB => (hp B hB).2 x, hs x⟩⟩

end KiwiLean.R403

