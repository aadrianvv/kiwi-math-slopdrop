import KiwiLean.P4a.KernelCovariance

/-! Strict two-rate inequality on a positive time interval.
This is strict Cauchy–Schwarz with the equality case excluded at the two endpoints. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

def mass (a t : ℝ) := (1 - exp (-a*t)^2) / (2*a)
def overlap (a l t : ℝ) := (exp (-a*t) - exp (-l*t))/(l-a)

variable {a l t : ℝ}

theorem decay_lt_one (ha : 0 < a) (ht : 0 < t) : exp (-a*t) < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) ht)

theorem decay_gap (ha : 0 < a) (ht : 0 < t) : 0 < 1 - exp (-a*t)^2 := by
  nlinarith [exp_pos (-a*t),decay_lt_one ha ht]

theorem mass_pos (ha : 0 < a) (ht : 0 < t) : 0 < mass a t :=
  div_pos (decay_gap ha ht) (by positivity)

theorem forward_mass (ha : 0 < a) (t : ℝ) :
    (∫ u in 0..t, exp (-a*u)^2) = mass a t := by
  have he (u : ℝ) : exp (-a*u)^2 = exp ((-(2*a))*u) := by
    rw [sq,← exp_add]; congr 1; ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left exp (show -(2*a) ≠ 0 by exact neg_ne_zero.mpr (by positivity)),
    integral_exp,mul_zero,exp_zero,smul_eq_mul,← he,mass]
  field_simp
  ring

theorem reverse_mass (ha : 0 < a) (t : ℝ) :
    (∫ u in 0..t, exp (-a*(t-u))^2) = mass a t := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ exp (-a*u)^2) t,sub_self,sub_zero]
  exact forward_mass ha t

theorem cross_mass (ha : 0 < a) (hl : a < l) (t : ℝ) :
    (∫ u in 0..t, exp (-a*(t-u)) * exp (-l*u)) = overlap a l t := by
  have hp := ha.trans hl
  have h := filter_impulse hl t
  simp_rw [impulse,mul_left_comm (exp (-a*(t-_))) (√(2*l))] at h
  rw [intervalIntegral.integral_const_mul,response,div_mul_eq_mul_div,
    mul_div_assoc] at h
  exact mul_left_cancel₀ (show √(2*l) ≠ 0 by positivity) h

private theorem endpoint_gap (ha : 0 < a) (hl : a < l) (ht : 0 < t) (c : ℝ) :
    ∃ u ∈ Icc 0 t, exp (-a*(t-u)) ≠ c * exp (-l*u) := by
  by_cases hc : exp (-a*t) = c
  · refine ⟨t,right_mem_Icc.mpr ht.le,?_⟩
    rw [sub_self,mul_zero,exp_zero,← hc,← exp_add]
    exact (exp_lt_one_iff.mpr (by nlinarith)).ne'
  · exact ⟨0,left_mem_Icc.mpr ht.le,by simpa using hc⟩

theorem mix_quadratic (ha : 0 < a) (hl : a < l) (ht : 0 < t) (c : ℝ) :
    2*c*overlap a l t < mass a t + c^2*mass l t := by
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun u ↦ (2*c)*(exp (-a*(t-u)) * exp (-l*u)))
    (g := fun u ↦ exp (-a*(t-u))^2 + c^2 * exp (-l*u)^2)
    ht (by fun_prop) (by fun_prop)
    (fun u _ ↦ by nlinarith [sq_nonneg (exp (-a*(t-u)) - c*exp (-l*u))])
    (by
      obtain ⟨u,hu,he⟩ := endpoint_gap ha hl ht c
      exact ⟨u,hu,by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]⟩)
  rw [intervalIntegral.integral_const_mul,cross_mass ha hl,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,reverse_mass ha,forward_mass (ha.trans hl)] at hi
  exact hi

theorem strict_mix (ha : 0 < a) (hl : a < l) (ht : 0 < t) :
    (overlap a l t)^2 < mass a t * mass l t := by
  have hp := mass_pos (ha.trans hl) ht
  have hh := mix_quadratic ha hl ht (overlap a l t / mass l t)
  field_simp at hh
  linarith

#print axioms cross_mass
#print axioms strict_mix
end
end KiwiLean.P4a
