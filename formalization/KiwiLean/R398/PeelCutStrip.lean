import KiwiLean.R398.PeelCutClip

/-!
# Logarithmic polar parameters centered at a disk boundary point

Each circular crosscut in the open disk is exactly one vertical
interval in the logarithmic strip, not a union of several intervals.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut
open MeasureTheory

def polar (b w : ℂ) := b * (1-Complex.exp w)

def strip := {w : ℂ | |w.im| < π ∧ ‖1-Complex.exp w‖ < 1}

theorem strip_open : IsOpen strip :=
  (isOpen_lt (show Continuous (fun w : ℂ => |w.im|) by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous (fun w : ℂ => ‖1-Complex.exp w‖) by fun_prop) continuous_const)

theorem polar_into {b : ℂ} (unit : ‖b‖ = 1) : MapsTo (polar b) strip (ball 0 1) := by
  intro w hw
  rw [mem_ball,dist_zero_right,polar,norm_mul,unit,one_mul]
  exact hw.2

theorem polar_injective {b : ℂ} (unit : ‖b‖ = 1) : InjOn (polar b) strip := by
  intro u hu v hv eq
  have ne := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hu.1).1 (abs_lt.mp hu.1).2.le
    (abs_lt.mp hv.1).1 (abs_lt.mp hv.1).2.le (sub_right_inj.mp (mul_left_cancel₀ ne eq))

theorem polar_onto {b v : ℂ} (unit : ‖b‖ = 1) (inside : v ∈ ball (0:ℂ) 1)
    {x : ℝ} (level : dist v b = exp x) : ∃ t, point x t ∈ strip ∧ polar b (point x t) = v := by
  let z := 1-b⁻¹*v
  have ne := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have read : b*(1-z) = v := by unfold z;rw [sub_sub_cancel,mul_inv_cancel_left₀ ne]
  have norm : ‖z‖ = exp x := by
    rw [← level,dist_comm,dist_eq_norm,show b-v = b*z by rw [← read];ring,norm_mul,unit,one_mul]
  have zn := norm_ne_zero_iff.mp (norm.trans_ne (exp_pos x).ne')
  have small : ‖1-z‖ < 1 := by
    rw [← one_mul ‖1-z‖,← unit,← norm_mul,read,unit]
    rwa [mem_ball,dist_zero_right] at inside
  have re : 0 < z.re := by
    have le := Complex.re_le_norm (1-z)
    rw [Complex.sub_re,Complex.one_re] at le
    linarith only [le,small]
  have eq : point x z.arg = Complex.log z := by
    apply Complex.ext
    · change x = _
      rw [Complex.log_re,norm,log_exp]
    · exact (Complex.log_im z).symm
  have e : Complex.exp (point x z.arg) = z := by rw [eq,Complex.exp_log zn]
  refine ⟨z.arg,⟨abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inl re.le)⟩,
    by rwa [e]⟩,?_⟩
  rw [polar,e,read]

theorem polar_sq (x t : ℝ) :
    ‖1-Complex.exp (point x t)‖^2 = 1 + (exp x)^2 - 2*exp x*cos t := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_one,one_mul,Complex.norm_exp,Complex.conj_re,Complex.exp_re]
  change 1^2 + (exp x)^2 - 2*(exp x*cos t) = _
  ring

theorem strip_between {x t u : ℝ} (ht : point x t ∈ strip) (le : |u| ≤ |t|) :
    point x u ∈ strip := by
  have tp : |t| < π := ht.1
  refine ⟨le.trans_lt tp,?_⟩
  have cosle := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) tp.le le
  rw [cos_abs,cos_abs] at cosle
  have old := ht.2
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,polar_sq] at old ⊢
  linarith only [old,mul_le_mul_of_nonneg_left cosle (exp_pos x).le]

theorem strip_interval {x a b : ℝ} (ha : point x a ∈ strip) (hb : point x b ∈ strip) :
    |b-a| ≤ 2*π ∧ MapsTo (point x) (uIcc a b) strip := by
  have h : |a| < π := ha.1
  have k : |b| < π := hb.1
  refine ⟨(abs_sub b a).trans (by linarith only [h,k]),?_⟩
  intro t ht
  rcases mem_uIcc.mp ht with m|m
  · rcases le_total 0 t with l|l
    · exact strip_between hb (by rw [abs_of_nonneg l];exact m.2.trans (le_abs_self _))
    · exact strip_between ha (by rw [abs_of_nonpos l];exact (neg_le_neg m.1).trans (neg_le_abs _))
  · rcases le_total 0 t with l|l
    · exact strip_between ha (by rw [abs_of_nonneg l];exact m.2.trans (le_abs_self _))
    · exact strip_between hb (by rw [abs_of_nonpos l];exact (neg_le_neg m.1).trans (neg_le_abs _))


end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
