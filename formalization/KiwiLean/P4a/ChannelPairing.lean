import KiwiLean.P4a.SchurBudget

/-! Pairing certificates for the continuous white-noise response functions.
Keeping integrability explicit prevents totalized integrals from masking
a failure of convergence. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

structure Pairing (f g : ℝ → ℝ) (x : ℝ) : Prop where
  integrable : IntegrableOn (fun u ↦ f u * g u) (Ioi (0 : ℝ))
  value : (∫ u in Ioi (0 : ℝ), f u * g u) = x

namespace Pairing
variable {f g h : ℝ → ℝ} {x y : ℝ}

theorem of_ne (hx : x ≠ 0) (he : (∫ u in Ioi (0 : ℝ), f u*g u) = x) :
    Pairing f g x := by
  refine ⟨?_,he⟩
  by_contra hn
  exact hx (he.symm.trans (integral_undef hn))

theorem symm (hh : Pairing f g x) : Pairing g f x := by
  constructor
  · simp_rw [mul_comm (g _)]
    exact hh.integrable
  · simp_rw [mul_comm (g _)]
    exact hh.value

theorem lin (hf : Pairing f h x) (hg : Pairing g h y) (a b : ℝ) :
    Pairing (fun u ↦ a * f u + b * g u) h (a*x+b*y) := by
  constructor
  · simp_rw [add_mul,mul_assoc]
    exact (hf.integrable.const_mul _).add (hg.integrable.const_mul _)
  · simp_rw [add_mul,mul_assoc]
    rw [integral_add (hf.integrable.const_mul _) (hg.integrable.const_mul _),
      integral_const_mul,integral_const_mul,hf.value,hg.value]

theorem diff (hf : Pairing f h x) (hg : Pairing g h y) (a b : ℝ) :
    Pairing (fun u ↦ a * f u - b * g u) h (a*x-b*y) := by
  simpa only [neg_mul,← sub_eq_add_neg] using hf.lin hg a (-b)

theorem scale (hf : Pairing f h x) (a : ℝ) :
    Pairing (fun u ↦ a * f u) h (a*x) := by
  simpa only [zero_mul,add_zero] using hf.lin hf a 0

theorem left_zero (h : ℝ → ℝ) : Pairing (fun _ ↦ 0) h 0 := by
  constructor <;> simp

theorem right_zero (h : ℝ → ℝ) : Pairing h (fun _ ↦ 0) 0 :=
  (left_zero h).symm

end Pairing

variable {a l : ℝ}

theorem impulse_pair (hl : 0 < l) : Pairing (impulse l) (impulse l) 1 :=
  Pairing.of_ne one_ne_zero (by simpa using impulse_integral hl 0)

theorem response_pair (ha : 0 < a) (hl : a < l) :
    Pairing (response a l) (response a l) (1/(a*(a+l))) := by
  have hp := ha.trans hl
  exact Pairing.of_ne (by positivity)
    (by simpa only [add_zero,filterCov_zero ha hl] using response_integral ha hl 0)

theorem response_fast (ha : 0 < a) (hl : a < l) :
    Pairing (response a l) (impulse l) (1/(a+l)) := by
  have hp := ha.trans hl
  exact Pairing.of_ne (by positivity) (impulse_response_cross ha hl)

theorem residual_fast (ha : 0 < a) (hl : a < l) (b : ℝ) :
    Pairing (residualPulse a l b) (impulse l) 0 := by
  have hh := (response_fast ha hl).diff (impulse_pair (ha.trans hl)) b (b/(a+l))
  rw [mul_one_div,mul_one,sub_self] at hh
  exact hh

def pulseVar (a l b : ℝ) := b^2/(a*(a+l)) - (b/(a+l))^2

theorem residual_pair (ha : 0 < a) (hl : a < l) (b : ℝ) :
    Pairing (residualPulse a l b) (residualPulse a l b) (pulseVar a l b) := by
  have hr := (response_pair ha hl).diff (response_fast ha hl).symm b (b/(a+l))
  have hh := hr.symm.diff (residual_fast ha hl b).symm b (b/(a+l))
  unfold pulseVar
  convert hh using 1
  · rfl
  · rfl
  · ring

#print axioms residual_pair
#print axioms residual_fast
end
end KiwiLean.P4a
