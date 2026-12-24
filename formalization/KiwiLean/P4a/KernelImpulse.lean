import KiwiLean.P4a.FilterRegression
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The two causal response functions for a unit OU noise channel. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

def impulse (l u : ℝ) := √(2*l) * exp (-l*u)

def response (a l u : ℝ) :=
  (√(2*l)/(l-a)) * (exp (-a*u) - exp (-l*u))

variable {a b l : ℝ}

theorem filter_impulse (hl : a < l) (u : ℝ) :
    (∫ v in 0..u, exp (-a*(u-v)) * impulse l v) = response a l u := by
  have he (v : ℝ) :
      exp (-a*(u-v)) * impulse l v = (√(2*l) * exp (-a*u)) * exp ((a-l)*v) := by
    unfold impulse
    rw [mul_left_comm,mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  have hg := sub_ne_zero.mpr hl.ne
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left exp hg,
    integral_exp,mul_zero,exp_zero,smul_eq_mul,response]
  have hx : exp (-a*u) * exp ((a-l)*u) = exp (-l*u) := by
    rw [← exp_add]; congr 1; ring
  rw [← hx,show l-a = -(a-l) by ring]
  field_simp
  ring

theorem exp_lag (a b t u : ℝ) :
    exp (-a*u) * exp (-b*(u+t)) = exp (-b*t) * exp (-(a+b)*u) := by
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem lag_integrable (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    IntegrableOn (fun u ↦ exp (-a*u) * exp (-b*(u+t))) (Ioi (0 : ℝ)) := by
  simp_rw [exp_lag]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos ha hb)) 0).const_mul _

theorem lag_integral (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), exp (-a*u) * exp (-b*(u+t))) = exp (-b*t)/(a+b) := by
  simp_rw [exp_lag]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos ha hb)),
    mul_zero,exp_zero,neg_div_neg_eq,mul_one_div]

theorem impulse_integral (hl : 0 < l) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), impulse l u * impulse l (u+t)) = exp (-l*t) := by
  simp_rw [impulse,mul_mul_mul_comm (√(2*l)) _ (√(2*l))]
  rw [integral_const_mul,lag_integral hl hl,Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem response_lag_integrable (ha : 0 < a) (hl : a < l) (hb : 0 < b) (t : ℝ) :
    IntegrableOn (fun u ↦ response a l u * exp (-b*(u+t))) (Ioi (0 : ℝ)) := by
  simp_rw [response,mul_assoc,sub_mul]
  exact ((lag_integrable ha hb t).sub (lag_integrable (ha.trans hl) hb t)).const_mul _

theorem response_lag (ha : 0 < a) (hl : a < l) (hb : 0 < b) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), response a l u * exp (-b*(u+t))) =
      √(2*l) * exp (-b*t) / ((a+b)*(l+b)) := by
  have hp := ha.trans hl
  have hg := sub_pos.mpr hl
  simp_rw [response,mul_assoc,sub_mul]
  rw [integral_const_mul,integral_sub (lag_integrable ha hb t) (lag_integrable hp hb t),
    lag_integral ha hb,lag_integral hp hb]
  field_simp
  ring

#print axioms filter_impulse
#print axioms impulse_integral
#print axioms response_lag
end
end KiwiLean.P4a
