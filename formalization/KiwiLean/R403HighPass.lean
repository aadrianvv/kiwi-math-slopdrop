import KiwiLean.R403FrameTrace

/-!
# R403 Part II §4: continuous high-pass tests

For U = χₐ(T*T), with χₐ rising linearly from 0 to 1 on [a,2a], the
operator T is bounded below on the image of U, while TU² approximates T.
This avoids any spectral projection onto an above-threshold subspace.
-/

open Filter Set
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.HighPass

def cut (a x : ℝ) : ℝ := min 1 (max 0 ((x - a) / a))

@[fun_prop] lemma continuous_cut (a : ℝ) : Continuous (cut a) := by
  unfold cut
  fun_prop

lemma bounds (a x : ℝ) : 0 ≤ cut a x ∧ cut a x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma lower {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (cut a x * cut a x) ≤ cut a x * x * cut a x := by
  rcases le_total a x with h | h
  · rw [mul_comm (cut a x) x, mul_assoc]
    exact mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
  · have he : cut a x = 0 := by
      rw [cut, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le),
        min_eq_right zero_le_one]
    simp [he]

lemma upper {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ‖(1 - cut a x * cut a x) * x * (1 - cut a x * cut a x)‖ ≤ 2 * a := by
  rcases le_total x (2*a) with h | h
  · have hh := bounds a x
    have hu : 0 ≤ 1 - cut a x * cut a x :=
      sub_nonneg.mpr ((mul_le_of_le_one_left hh.1 hh.2).trans hh.2)
    have hl := sub_le_self (1:ℝ) (mul_self_nonneg (cut a x))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hu hx) hu)]
    exact (mul_le_of_le_one_right (mul_nonneg hu hx) hl).trans
      ((mul_le_of_le_one_left hx hl).trans h)
  · have he : cut a x = 1 := by
      rw [cut, min_eq_left]
      exact le_max_of_le_right ((le_div_iff₀ ha).mpr (by linarith))
    simp only [he, one_mul, sub_self, zero_mul, norm_zero]
    positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : ℝ}

def window (T : H →L[ℂ] H) (a : ℝ) : H →L[ℂ] H := cfc (cut a) (star T * T)

lemma window_norm (T : H →L[ℂ] H) (a : ℝ) : ‖window T a‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x _
  rw [Real.norm_eq_abs, abs_of_nonneg (bounds a x).1]
  exact (bounds a x).2

lemma lower_op (T : H →L[ℂ] H) (ha : 0 < a) :
    algebraMap ℝ (H →L[ℂ] H) a * (star (window T a) * window T a) ≤
      star (T * window T a) * (T * window T a) := by
  let S := star T * T
  have hh : IsSelfAdjoint S := (star_mul_self_nonneg T).isSelfAdjoint
  have h := (cfc_le_iff (fun x ↦ a * (cut a x * cut a x))
    (fun x ↦ cut a x * id x * cut a x) S (ha := hh)).mpr (fun x _ ↦ lower ha x)
  rw [cfc_mul (fun _ ↦ a) _, cfc_const a S hh, cfc_mul (cut a) (cut a),
    cfc_mul _ (cut a), cfc_mul (cut a) id, cfc_id ℝ S hh] at h
  rw [star_mul, show star (window T a) = window T a from IsSelfAdjoint.cfc.star_eq,
    ← mul_assoc _ T (window T a), mul_assoc (window T a) (star T) T]
  exact h

lemma star_energy (T : H →L[ℂ] H) (u : H) :
    RCLike.re ⟪u, (star T * T) u⟫ = ‖T u‖ ^ 2 := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

theorem lower_window (T : H →L[ℂ] H) (ha : 0 < a) (u : H) :
    a * ‖window T a u‖ ^ 2 ≤ ‖T (window T a u)‖ ^ 2 := by
  have h := (ContinuousLinearMap.le_def.mp (lower_op T ha)).re_inner_nonneg_right u
  rw [sub_apply, inner_sub_right, map_sub, star_energy, mul_apply_eq_comp,
    mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_right, RCLike.smul_re, star_energy, sub_nonneg] at h
  exact h

theorem upper_window (T : H →L[ℂ] H) (ha : 0 < a) :
    ‖T - T * (window T a * window T a)‖ ^ 2 ≤ 2 * a := by
  let S := star T * T
  let U := window T a
  let f (x : ℝ) := 1 - cut a x * cut a x
  have hS : IsSelfAdjoint S := (star_mul_self_nonneg T).isSelfAdjoint
  have hU : IsSelfAdjoint U := IsSelfAdjoint.cfc
  have hf : Continuous f := by unfold f; fun_prop
  have he : cfc f S = 1 - U * U := by
    unfold f
    rw [cfc_sub (fun _ ↦ (1:ℝ)) _, cfc_const _ S hS, map_one, cfc_mul (cut a) (cut a) S]
    rfl
  have hm : ‖cfc (fun x ↦ f x * id x * f x) S‖ ≤ 2 * a := by
    apply norm_cfc_le (by positivity)
    intro x hx
    exact upper ha (spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) hx)
  rw [cfc_mul _ f, cfc_mul f id, cfc_id ℝ S hS, he] at hm
  change ‖T - T * (U * U)‖ ^ 2 ≤ _
  rw [show T - T * (U * U) = T * (1 - U * U) by rw [mul_sub, mul_one],
    sq, ← CStarRing.norm_star_mul_self, star_mul, star_sub, star_one, star_mul, hU.star_eq,
    ← mul_assoc, mul_assoc (1 - U * U) (star T) T]
  exact hm

#print axioms lower_window
#print axioms upper_window
end KiwiLean.R403.HighPass
