import KiwiLean.R007.CuspPath

/-! # A comparison of the two stationary covariance kernels

The covariance of normalized integrated Brownian motion bounds the cusp
kernel on either side, with a slowdown by √3 in the upper bound.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

private theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    2*(1+x) ≤ 3*exp ((1-1/√3)*x) - exp ((1-3/√3)*x) := by
  let b := 1-1/√3
  let c := 1-3/√3
  have hs : (1:ℝ) < √3 := (lt_sqrt zero_le_one).2 (by norm_num)
  have ht : √3 < (3:ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by positivity)).2 hs)
  have hc : c < 0 := sub_neg.mpr ((one_lt_div (by positivity)).2 ht)
  have he : 3*b^2 = c^2 := by
    unfold b c
    field_simp
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have he' : 3*b-c = 2 := by unfold b c; ring
  let f (z : ℝ) := 3*exp (b*z) - exp (c*z) - 2*z
  have hf (z : ℝ) : HasDerivAt f (3*(exp (b*z)*b) - exp (c*z)*c - 2) z := by
    have H (a : ℝ) : HasDerivAt (fun y => a*y) a z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul a
    exact (((H b).exp.const_mul 3).sub (H c).exp).sub (H 2)
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg hf
    intro z
    change 0 ≤ 3*(exp (b*z)*b) - exp (c*z)*c - 2
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (b*z)) hb.le,
      mul_le_mul_of_nonpos_right (add_one_le_exp (c*z)) hc.le,congrArg (· * z) he,he']
  have hu := hm hx
  simp only [f,mul_zero,exp_zero] at hu
  change _ ≤ 3*exp (b*x) - exp (c*x)
  linarith

theorem brownian_sandwich {t : ℝ} (ht : 0 ≤ t) :
    (3*exp (-(1/2)*t) - exp (-(1/2)*t)^3)/2 ≤ (1+t/2)*exp (-t/2) ∧
    (1+t/2)*exp (-t/2) ≤ (3*exp (-(1/2)*(1/√3*t)) - exp (-(1/2)*(1/√3*t))^3)/2 := by
  have cube (y : ℝ) : exp (-(1/2)*y)^3 = exp (-(3/2)*y) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [cube,cube]
  constructor
  · apply le_of_mul_le_mul_right _ (exp_pos (t/2))
    rw [div_mul_eq_mul_div,sub_mul,mul_assoc,←exp_add,←exp_add,
      mul_assoc,←exp_add]
    rw [show -(1/2)*t + t/2 = 0 by ring, show -t/2 + t/2 = 0 by ring,
      show -(3/2)*t + t/2 = -t by ring,exp_zero]
    linarith [add_one_le_exp (-t)]
  apply le_of_mul_le_mul_right _ (exp_pos (t/2))
  rw [mul_assoc,←exp_add,div_mul_eq_mul_div,sub_mul,mul_assoc,←exp_add,←exp_add]
  rw [show -t/2 + t/2 = 0 by ring,exp_zero,
    show -(1/2)*(1/√3*t) + t/2 = (1-1/√3)*(t/2) by ring,
    show -(3/2)*(1/√3*t) + t/2 = (1-3/√3)*(t/2) by ring]
  linarith [tangent (t/2) (by positivity)]

#print axioms brownian_sandwich
end KiwiLean.R007.Gaussian
