import KiwiLean.R406.OrderBlowup
import KiwiLean.R406.FactorLog

/-! Compactness of the normalized analytic logarithms on the slit plane.
For each scale, the additive imaginary constant is chosen so that the
logarithm vanishes at the central basepoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer
namespace Blowup

variable {g : ℂ → ℂ} {a : ℝ} (S : Blowup g a)

structure Chart (n : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F (ball 0 1)
  zero : F 0 = 0
  real : ∀ z ∈ ball (0:ℂ) 1, (F z).re =
    log ‖g (-(S.r n:ℂ)*slit z)‖ / S.L n - log ‖g (-(S.r n:ℂ))‖ / S.L n

lemma chart (n : ℝ) (rp : 0 < S.r n) : ∃ F, S.Chart n F := by
  let f (z : ℂ) := g (-(S.r n:ℂ)*slit z)
  have D : DifferentiableOn ℂ f (ball 0 1) :=
    S.entire.comp_differentiableOn (diff_slit.const_mul _)
  have N : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0 := fun _ hz => slit_nonzero S.axis rp hz
  obtain ⟨L,h0,dL,e⟩ := disk_log one_pos D N
  refine ⟨fun z => L z / S.L n,dL.div_const _,by simp [h0],?_⟩
  have E : f 0 = g (-(S.r n:ℂ)) := by simp [f,slit_zero]
  have np := norm_pos_iff.mpr (N 0 (mem_ball_self one_pos))
  intro z hz
  change (L z / S.L n).re = log ‖f z‖ / S.L n - _
  rw [Complex.div_ofReal_re,←E,e z hz,norm_mul,Complex.norm_exp,log_mul np.ne'
    (exp_pos _).ne',log_exp,add_div,add_sub_cancel_left]

lemma bounded_charts {F : ℝ → ℂ → ℂ} (h : ∀ᶠ n in atTop, S.Chart n (F n)) :
    LocallyBounded atTop F := by
  intro r rp rl
  obtain ⟨s,rs,sl⟩ := exists_between rl
  obtain ⟨B,bp,hB⟩ := slit_bound sl
  obtain ⟨M,mp,hM⟩ := S.bounded B bp
  have sp := rp.trans rs
  have dp := sub_pos.mpr rs
  have ep : 0 < M+1 := by positivity
  refine ⟨2*(M+1)*r/(s-r),by positivity,?_⟩
  filter_upwards [h,hM,S.central.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)),
    S.rad.eventually (eventually_gt_atTop 0),
    S.big.eventually (eventually_gt_atTop 0)] with n hn mn cn rn ln
  have R : MapsTo (F n) (ball 0 s) {z | z.re ≤ M+1} := by
    intro w hw
    have H := ball_subset_ball sl.le hw
    have ne := slit_nonzero S.axis rn H
    change (F n w).re ≤ M+1
    rw [hn.real _ H]
    have L := mn (-slit w) (by rw [norm_neg];exact hB w hw)
    rw [mul_neg,←neg_mul] at L
    have K := (div_le_iff₀ ln).mpr ((log_le_log (norm_pos_iff.mpr ne)
      (le_add_of_nonneg_left zero_le_one)).trans L)
    linarith
  intro z hz
  have K := Complex.borelCaratheodory_zero ep
    (hn.diff.mono (ball_subset_ball sl.le)) R sp (ball_subset_ball rs.le hz) hn.zero
  have hr := mem_ball_zero_iff.mp hz
  apply K.trans
  gcongr

lemma charts : ∃ F : ℝ → ℂ → ℂ,
    (∀ᶠ n in atTop, S.Chart n (F n)) ∧ LocallyBounded atTop F := by
  have E (n : ℝ) : ∃ F, 0 < S.r n → S.Chart n F := by
    by_cases h : 0 < S.r n
    · obtain ⟨F,H⟩ := S.chart n h
      exact ⟨F,fun _ => H⟩
    exact ⟨0,fun hn => (h hn).elim⟩
  choose F hF using E
  have H := (S.rad.eventually (eventually_gt_atTop 0)).mono hF
  exact ⟨F,H,S.bounded_charts H⟩

end Blowup
end Transfer
end KiwiLean.R406
