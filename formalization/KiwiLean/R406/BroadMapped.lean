import KiwiLean.R406.BroadLimit
import KiwiLean.R406.BroadRetain

/-! Compactness along any holomorphic disk omitting the designated
value, if one fixed interior point is non-collapsing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer
namespace Frame

variable {g : ℂ → ℂ} {a : ℝ} (S : Frame g a)
  {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop)

include hu

lemma mapped {f H : ℂ → ℂ} (D : Differentiable ℂ f)
    (bound : ∀ z, ‖f z‖ ≤ 1 + ‖g z‖)
    (dh : DifferentiableOn ℂ H disk)
    (ne : ∀ r : ℝ, 0 < r → ∀ z ∈ disk, f (r*H z) ≠ 0)
    (anchor : ∃ v ∈ disk, ∀ᶠ n in (u : Filter ℝ),
      -1 ≤ log ‖f (S.r n * H v)‖ / S.L n) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P disk ∧
      TendstoLocallyUniformlyOn (fun n z => log ‖f (S.r n * H z)‖ / S.L n)
        (fun z => (P z).re) (u : Filter ℝ) disk := by
  apply disk_convergence _ _ anchor
  · filter_upwards [(S.rad.eventually (eventually_gt_atTop 0)).filter_mono hu] with n rp
    exact ⟨D.comp_differentiableOn (dh.const_mul _),ne _ rp⟩
  intro R _ rl
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (dh.continuousOn.mono (closedBall_subset_ball rl))
  obtain ⟨K,kp,hK⟩ := S.bounded (max 1 M) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨K,kp,?_⟩
  apply Eventually.filter_mono hu
  filter_upwards [hK,S.big.eventually (eventually_gt_atTop 0),
    S.rad.eventually (eventually_gt_atTop 0)] with n kn ln rn
  intro z hz
  rw [div_le_iff₀ ln]
  exact (log_le_log (norm_pos_iff.mpr (ne _ rn z (ball_subset_ball rl.le hz))) (bound _)).trans
    (kn _ ((hM z (ball_subset_closedBall hz)).trans (le_max_right _ _)))

lemma main_limit :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (strip π) ∧
      TendstoLocallyUniformlyOn (fun n z => log ‖value g (S.r n) z‖ / S.L n)
        (fun z => (P z).re) (u : Filter ℝ) (strip π) ∧
      ∃ z ∈ strip π, 0 < (P z).re := by
  obtain ⟨w,nw,hw⟩ := S.retain hu
  let v := Complex.log (-w)
  have nz : -w ≠ 0 := neg_ne_zero.mpr (by rintro rfl; exact nw rfl)
  have K : v ∈ strip π := by
    change |(Complex.log (-w)).im| < π
    rw [Complex.log_im,abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa using nw))⟩
  have E : -slit (chart v) = w := by rw [slit_chart K];unfold v;rw [Complex.exp_log nz,neg_neg]
  have anchor : ∃ y ∈ disk, ∀ᶠ n in (u : Filter ℝ), -1 ≤ log ‖g (S.r n * -slit y)‖ / S.L n := by
    refine ⟨chart v,chart_mem K,?_⟩
    filter_upwards [hw] with n hn
    rw [E]
    linarith
  obtain ⟨P,dP,tP⟩ := S.mapped hu S.entire (fun _ => le_add_of_nonneg_left zero_le_one)
    (H := fun z => -slit z) diff_slit.neg
    (fun r rp z hz => by rw [mul_neg,←neg_mul]; exact slit_nonzero S.axis rp hz) anchor
  have M : MapsTo chart (strip π) disk := fun _ hz => chart_mem hz
  refine ⟨P ∘ chart,dP.comp diff_chart M,?_,v,K,?_⟩
  · apply (tP.comp chart M diff_chart.continuousOn).congr
    intro n z hz
    simp only [Function.comp_apply,value,slit_chart hz,mul_neg,neg_mul]
  have T := tP.tendsto_at (chart_mem K)
  simp only [E] at T
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (ge_of_tendsto T hw)

end Frame
end Transfer
end KiwiLean.R406
