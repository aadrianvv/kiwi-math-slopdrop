import KiwiLean.R406.OrderDisk
import KiwiLean.R406.OrderNear
import KiwiLean.R406.JoinShape

/-! The compact logarithmic limit vanishes by analytic continuation.
In particular growth at every fixed nonreal point of the rescaled
plane is negligible. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer
namespace Blowup

variable {g : ℂ → ℂ} {a : ℝ} (S : Blowup g a)
  {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop)

include hu

lemma disk_vanish (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) :
    Tendsto (fun n => log ‖g (-(S.r n:ℂ) * slit w)‖ / S.L n) (u : Filter ℝ) (𝓝 0) := by
  obtain ⟨F,H,B⟩ := S.charts
  have H' := H.filter_mono hu
  have B' : LocallyBounded (u : Filter ℝ) F := by
    intro r rp rl
    obtain ⟨M,mp,hM⟩ := B r rp rl
    exact ⟨M,mp,hM.filter_mono hu⟩
  obtain ⟨P,D,T⟩ := disk_limit u B' (H'.mono fun _ h => h.diff)
  have L (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      Tendsto (fun n => log ‖g (-(S.r n:ℂ) * slit z)‖ / S.L n)
        (u : Filter ℝ) (𝓝 (P z).re) := by
    have X := ((Complex.continuous_re.tendsto _).comp (T z hz)).add (S.central.mono_left hu)
    rw [add_zero] at X
    apply X.congr'
    filter_upwards [H'] with n hn
    exact (congrArg (· + _) (hn.real z hz)).trans (sub_add_cancel _ _)
  obtain ⟨δ,dp,dl,near⟩ := S.near_zero
  have E : ∀ᶠ z in 𝓝 (0:ℂ), (P z).re = 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
    exact tendsto_nhds_unique (L z (ball_subset_ball dl.le hz)) ((near z hz).mono_left hu)
  have K := const_of_real isOpen_ball (convex_ball _ _) D (mem_ball_self one_pos) E w hw
  have Q := L w hw
  rwa [K,E.self_of_nhds] at Q

lemma off_axis (w : ℂ) (hw : w.im ≠ 0) :
    Tendsto (fun n => mass g (S.r n*w) / S.L n) (u : Filter ℝ) (𝓝 0) := by
  have nz : -w ≠ 0 := neg_ne_zero.mpr (by rintro rfl; exact hw rfl)
  have K : Complex.log (-w) ∈ strip π := by
    change |(Complex.log (-w)).im| < π
    rw [Complex.log_im,abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa using hw))⟩
  have H := S.disk_vanish hu _ (chart_mem K)
  simp only [slit_chart K,Complex.exp_log nz,neg_mul_neg] at H
  have T : Tendsto (fun n => log 2 / S.L n) (u : Filter ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (S.big.mono_left hu)
  have V := T.add H.abs
  rw [abs_zero,add_zero] at V
  apply squeeze_zero' _ _ V
  · filter_upwards [(S.big.eventually (eventually_gt_atTop 0)).filter_mono hu] with n lp
    exact div_nonneg (mass_nonneg _ _) lp.le
  filter_upwards [(S.rad.eventually (eventually_gt_atTop 0)).filter_mono hu,
    (S.big.eventually (eventually_gt_atTop 0)).filter_mono hu] with n rp lp
  have N := slit_nonzero S.axis rp (chart_mem K)
  rw [slit_chart K,Complex.exp_log nz,neg_mul_neg] at N
  have np := norm_pos_iff.mpr N
  rw [abs_div,abs_of_pos lp,←add_div]
  apply div_le_div_of_nonneg_right _ lp.le
  rw [mass,log_le_iff_le_exp (by positivity),exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  have U := exp_le_exp.mpr (le_abs_self (log ‖g (S.r n*w)‖))
  rw [exp_log np] at U
  linarith [one_le_exp_iff.mpr (abs_nonneg (log ‖g (S.r n*w)‖))]

end Blowup
end Transfer
end KiwiLean.R406
