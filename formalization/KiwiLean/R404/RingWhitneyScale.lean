import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic
/-! # Exact near-boundary scale comparisons. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real
theorem nearest_unit (u : ℂ) (hu : ‖u‖<1) : ∃ b : ℂ, ‖b‖=1 ∧ dist u b=1-‖u‖ := by
  let b := Complex.exp (u.arg*Complex.I)
  have bu : ‖b‖=1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨b,bu,?_⟩
  have eq : u-b = (((‖u‖-1:ℝ):ℂ))*b := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    exact congrArg (fun w => w-b) (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [dist_eq_norm,eq,norm_mul,bu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hu.le)]
  ring

theorem whitney_scalar {a h c l : ℝ} (_ap : 0<a) (sm : a≤1/2048) (hp : 0<h) (cp : 0<c) :
    (l < a*c/4096 → l < c ∧ l ≤ c/2048 ∧ (4096/c*l)*h < a*h) ∧
    (l < a*h → l ≤ h/2048 ∧ (4096/h*l)*c < (4096*a)*c) := by
  have a1 : a ≤ 1 := sm.trans (by norm_num)
  constructor
  · intro hl
    have le := mul_le_mul_of_nonneg_right a1 cp.le
    have scaled : 4096/c*l < a := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ cp]; linarith only [hl]
    exact ⟨by linarith only [le,hl,cp],by linarith only [le,hl,cp],mul_lt_mul_of_pos_right scaled hp⟩
  · intro hl
    have le := mul_le_mul_of_nonneg_right sm hp.le
    have scaled : 4096/h*l < 4096*a := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; linarith only [hl]
    exact ⟨by linarith only [hl,le],mul_lt_mul_of_pos_right scaled cp⟩

#print axioms nearest_unit
#print axioms whitney_scalar
end KiwiLean.R404.RingTransfer
