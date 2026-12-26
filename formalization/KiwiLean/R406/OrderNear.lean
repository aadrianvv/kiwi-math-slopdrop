import KiwiLean.R406.OrderBlowup
import KiwiLean.R406.SchottkySharp
import KiwiLean.R406.DiskChart

/-! A neighborhood of the negative ray has the same negligible growth
as the central ray itself, by Schottky's estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer
namespace Blowup

variable {g : ℂ → ℂ} {a : ℝ} (S : Blowup g a)
include S

lemma geometry {z : ℂ} (h : g z = 1) : cos a*‖z‖ = z.re ∧ z.re ≤ ‖z‖/2 := by
  obtain ⟨t,tp,rfl|rfl⟩ := S.pair z h <;>
    rw [norm_mul,norm_rot,one_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg tp,
      Complex.re_mul_ofReal,rot,Complex.exp_re,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_im,Complex.ofReal_re,neg_zero,exp_zero,one_mul]
  all_goals
    try rw [cos_neg]
    have cl := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/3)
      (by linarith [S.angle.hi,pi_pos] : a ≤ π) S.angle.lo
    rw [cos_pi_div_three] at cl
    exact ⟨rfl,by nlinarith⟩

lemma near_zero : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z ∈ ball (0:ℂ) δ,
    Tendsto (fun n => log ‖g (-(S.r n:ℂ) * slit z)‖ / S.L n) atTop (𝓝 0) := by
  have C := diff_slit.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℂ)) one_pos))
  have cl := cos_lt_cos_of_nonneg_of_le_pi (by linarith [S.angle.lo,pi_pos] : 0 ≤ a)
    le_rfl S.angle.hi
  rw [cos_pi] at cl
  have E : -(slit 0).re < cos a * ‖slit 0‖ := by simpa [slit_zero] using cl
  have J := (Complex.continuous_re.continuousAt.comp C).neg.eventually_lt
    (C.norm.const_mul (cos a)) E
  obtain ⟨R,rp,H⟩ := Metric.mem_nhds_iff.mp J
  obtain ⟨s,sp,ss⟩ := exists_between (lt_min rp one_pos)
  have sr := ss.trans_le (min_le_left _ _)
  have sl := ss.trans_le (min_le_right _ _)
  let δ := s/2
  have dp := half_pos sp
  have ds := half_lt_self sp
  refine ⟨δ,dp,ds.trans sl,fun z hz => ?_⟩
  let B := (δ + ‖z‖) / (δ - ‖z‖)
  have T : Tendsto (fun n => Schottky.loss δ s * (2*π) / S.L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop S.big
  have V := T.max (S.central.abs.const_mul B)
  rw [abs_zero,mul_zero,max_self] at V
  apply squeeze_zero_norm' _ V
  filter_upwards [S.rad.eventually (eventually_gt_atTop 0),
    S.big.eventually (eventually_gt_atTop 0)] with n rn ln
  let f (z : ℂ) := g (-(S.r n:ℂ)*slit z)
  have df : DifferentiableOn ℂ f (ball 0 s) :=
    S.entire.comp_differentiableOn ((diff_slit.mono (ball_subset_ball sl.le)).const_mul _)
  have ne (w : ℂ) (hw : w ∈ ball (0:ℂ) s) : f w ≠ 0 ∧ f w ≠ 1 := by
    refine ⟨slit_nonzero S.axis rn (ball_subset_ball sl.le hw),fun e => ?_⟩
    have wp : -(slit w).re < cos a * ‖slit w‖ := H (ball_subset_ball sr.le hw)
    have K := (S.geometry e).1
    rw [neg_mul,norm_neg,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos rn,
      Complex.neg_re,Complex.re_ofReal_mul] at K
    linarith [mul_lt_mul_of_pos_left wp rn]
  have E := Schottky.sharp dp ds df ne (mem_ball_zero_iff.mp hz)
  have G : f 0 = g (-(S.r n:ℂ)) := by simp [f,slit_zero]
  rw [G] at E
  simp only [Schottky.height,abs_div,abs_of_pos two_pi_pos] at E
  change ‖log ‖f z‖ / S.L n‖ ≤ max _ (B * _)
  rw [norm_eq_abs,abs_div,abs_of_pos ln,abs_div,abs_of_pos ln,←mul_div_assoc,
    max_div_div_right ln.le]
  apply div_le_div_of_nonneg_right _ ln.le
  rw [←mul_div_assoc] at E
  exact (div_le_div_iff_of_pos_right two_pi_pos).mp (by rwa [←max_div_div_right two_pi_pos.le,
    mul_div_cancel_right₀ _ two_pi_pos.ne'])

end Blowup
end Transfer
end KiwiLean.R406
