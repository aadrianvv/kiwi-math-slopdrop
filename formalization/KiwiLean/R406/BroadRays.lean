import KiwiLean.R406.OrderRight
import Mathlib.Topology.Compactness.CountablyCompact

/-! The three-ray configuration beyond a right angle. Genus-zero
growth is impossible because the leftward one-rays would carry
unbounded modulus. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer

structure Broad (a : ℝ) : Prop where
  lo : π/2 < a
  hi : a < π

namespace Broad

variable {a : ℝ} (p : Broad a)
include p

lemma pos : 0 < a := by linarith [p.lo,pi_pos]
lemma wide : Wide a := ⟨by linarith [p.lo,pi_pos],p.hi⟩
lemma gap_pos : 0 < gap a := sub_pos.mpr p.hi
lemma gap_small : gap a < π/2 := by unfold gap; linarith [p.lo]
lemma rate : 1 < sectorOrder a := by
  rw [sectorOrder,lt_div_iff₀ (by linarith [p.gap_pos] : 0 < 2 * gap a)]
  linarith [p.gap_small]

lemma pair {z : ℂ} (h : ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)) :
    z.re = cos a * ‖z‖ ∧ z.re ≤ 0 := by
  have H := cos_lt_cos_of_nonneg_of_le_pi (by positivity) p.hi.le p.lo
  rw [cos_pi_div_two] at H
  obtain ⟨t,tp,rfl|rfl⟩ := h <;>
    rw [norm_mul,norm_rot,one_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg tp,
      Complex.re_mul_ofReal,rot,Complex.exp_re,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_im,Complex.ofReal_re,neg_zero,exp_zero,one_mul]
  · exact ⟨rfl,mul_nonpos_of_nonpos_of_nonneg H.le tp⟩
  rw [cos_neg]
  exact ⟨rfl,mul_nonpos_of_nonpos_of_nonneg H.le tp⟩

end Broad

structure Rays (g : ℂ → ℂ) (a : ℝ) : Prop where
  angle : Broad a
  entire : Differentiable ℂ g
  axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t
  many : Set.Infinite {z | g z = 0}
  pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)
  ones : Set.Infinite {z | g z = 1}
  order : OrderAtMost g (sectorOrder a)

namespace Rays

variable {g : ℂ → ℂ} {a : ℝ} (S : Rays g a)
include S

lemma remote (R : ℝ) : ∃ z, R < ‖z‖ ∧ g z = 1 := by
  by_contra! h
  have L : {z | g z = 1} ⊆ closedBall (0:ℂ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt (fun e => h z e hz)
  obtain ⟨x,_,H⟩ := (isCompact_closedBall (0:ℂ) R).isCountablyCompact.exists_accPt_of_infinite
    L S.ones
  have E : g = fun _ => 1 :=
    (S.entire.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq analyticOnNhd_const
      (accPt_iff_frequently_nhdsNE.mp H)
  obtain ⟨w,hw⟩ := S.many.nonempty
  exact one_ne_zero ((congrFun E w).symm.trans hw)

lemma no_radial (h : Radial g) : False := by
  have C := cos_lt_cos_of_nonneg_of_le_pi (by positivity) S.angle.hi.le S.angle.lo
  rw [cos_pi_div_two] at C
  have T : Tendsto (fun r : ℝ => -(cos a)*r) atTop atTop :=
    tendsto_id.const_mul_atTop (neg_pos.mpr C)
  obtain ⟨R,H⟩ := eventually_atTop.1
    ((h.large_on_axis 0).comp T |>.eventually (eventually_gt_atTop 1))
  obtain ⟨z,hz,gz⟩ := S.remote R
  have B := H _ hz.le
  simp only [Function.comp_apply,value,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,neg_neg] at B
  have V := h.compare (z := ↑(cos a)*↑‖z‖) (w := z)
    (by rw [←Complex.ofReal_mul,Complex.ofReal_re,(S.angle.pair (S.pair z gz)).1])
    (by rw [norm_mul,Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
  rw [gz,norm_one] at V
  exact B.not_ge V

lemma counter : Counter g (1/2) := by
  by_contra H
  unfold Counter at H
  push Not at H
  obtain ⟨M,mp,B⟩ := H
  have p : 0 < (1:ℝ)/2 := by norm_num
  have q : (1:ℝ)/2 < 1 := by norm_num
  have O : OrderAtMost g (1/2) := by
    intro c cp
    refine ⟨2*M,by positivity,fun z => (B z).trans (exp_le_exp.mpr ?_)⟩
    have K : ‖z‖^((1:ℝ)/2) ≤ 1 + ‖z‖^c := by
      rcases le_total ‖z‖ 1 with h|h
      · exact (rpow_le_one (norm_nonneg _) h p.le).trans (le_add_of_nonneg_right (by positivity))
      exact (rpow_le_rpow_of_exponent_le h cp.le).trans (le_add_of_nonneg_left zero_le_one)
    linarith [mul_le_mul_of_nonneg_left K mp.le,show 0 ≤ M * ‖z‖^c by positivity]
  exact S.no_radial ⟨S.entire,S.axis,S.many,shifted_product O p q S.entire S.axis S.many⟩

end Rays
end Transfer
end KiwiLean.R406
