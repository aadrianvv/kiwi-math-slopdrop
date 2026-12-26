import KiwiLean.R406.BroadSign

/-! The sign of the principal limiting real part on each of the three
open angular intervals is fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer
namespace Main

variable {g : ℂ → ℂ} {a : ℝ} (S : Main g a)

def positive (z : ℂ) := 0 < (S.P z).re

lemma zone {l r : ℝ} (lr : ∀ t : ℝ, l < t → t < r → |t| < π ∧ |t| ≠ gap a)
    {z w : ℂ} (hz : l < z.im ∧ z.im < r) (hw : l < w.im ∧ w.im < r) :
    S.positive z ↔ S.positive w := by
  let U := {z : ℂ | l < z.im ∧ z.im < r}
  have C : Convex ℝ U := by
    intro x hx y hy k m kp mp e
    change l < (k • x + m • y).im ∧ (k • x + m • y).im < r
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
    exact convex_Ioo l r hx hy kp mp e
  have E : U ⊆ strip π := fun z hz => (lr z.im hz.1 hz.2).1
  have F : ContinuousOn (fun z => (S.P z).re) U :=
    Complex.continuous_re.comp_continuousOn (S.diff.continuousOn.mono E)
  have L (x y : ℂ) (hx : x ∈ U) (hy : y ∈ U) (px : S.positive x) : S.positive y := by
    by_contra py
    obtain ⟨v,hv,eq⟩ := C.isPreconnected.intermediate_value hy hx F
      (show (0:ℝ) ∈ Icc (S.P y).re (S.P x).re from ⟨le_of_not_gt py,le_of_lt px⟩)
    exact S.no_zero (E hv) (lr v.im hv.1 hv.2).2 eq
  exact ⟨L _ _ hz hw,L _ _ hw hz⟩

lemma middle {z : ℂ} (hz : z ∈ strip (gap a)) : S.positive z ↔ S.positive 0 := by
  have p := S.angle.gap_pos
  apply S.zone (l := -gap a) (r := gap a) _ (abs_lt.mp hz)
    (by simp [p])
  intro t l r
  have H := abs_lt.mpr ⟨l,r⟩
  exact ⟨H.trans (by linarith [S.angle.gap_small,pi_pos]),H.ne⟩

lemma top {z w : ℂ} (hz : gap a < z.im ∧ z.im < π) (hw : gap a < w.im ∧ w.im < π) :
    S.positive z ↔ S.positive w := by
  apply S.zone _ hz hw
  intro t l r
  rw [abs_of_pos (S.angle.gap_pos.trans l)]
  exact ⟨r,l.ne'⟩

lemma bottom {z w : ℂ} (hz : -π < z.im ∧ z.im < -gap a) (hw : -π < w.im ∧ w.im < -gap a) :
    S.positive z ↔ S.positive w := by
  apply S.zone _ hz hw
  intro t l r
  rw [abs_of_neg (r.trans (neg_neg_of_pos S.angle.gap_pos))]
  exact ⟨by linarith,by linarith⟩

lemma cap (z : ℂ) (hz : z ∈ strip π) :
    (S.P z).re ≤ exp ((1/2)*z.re) + exp (S.d * z.re) := by
  have H := S.decay.add_const (‖Complex.exp z‖^(1/2:ℝ)) |>.add_const (‖Complex.exp z‖^S.d)
  simp only [zero_add,Complex.norm_exp,←exp_mul] at H
  rw [mul_comm (1/2:ℝ),mul_comm S.d]
  apply le_of_tendsto_of_tendsto (S.lim.tendsto_at hz) (H.mono_left S.hu)
  apply Eventually.filter_mono S.hu
  filter_upwards [S.rad.eventually (eventually_gt_atTop 0),
    S.big.eventually (eventually_gt_atTop 0)] with n rn ln
  have E := S.upper n (-Complex.exp z)
  rw [mul_neg,←neg_mul,norm_neg,Complex.norm_exp,←exp_mul,←exp_mul] at E
  rw [div_le_iff₀ ln]
  exact (log_le_log (norm_pos_iff.mpr (S.nonzero hz rn))
    (le_add_of_nonneg_left zero_le_one)).trans E

end Main
end Transfer
end KiwiLean.R406
