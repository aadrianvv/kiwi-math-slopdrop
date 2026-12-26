import KiwiLean.R406.FactorLog
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! A sharp Harnack estimate for the logarithmic modulus on the large-value component. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

theorem harnack {f : ℂ → ℂ} {r : ℝ} (rp : 0 < r)
    (df : DifferentiableOn ℂ f (ball 0 r)) (big : ∀ z ∈ ball (0:ℂ) r, 1 < ‖f z‖)
    {z : ℂ} (hz : ‖z‖ < r) :
    Real.log ‖f z‖ ≤ (r + ‖z‖)/(r - ‖z‖)*Real.log ‖f 0‖ := by
  obtain ⟨L,h0,dL,e⟩ := disk_log rp df (fun w hw =>
    norm_pos_iff.mp (zero_lt_one.trans (big w hw)))
  have one := big 0 (mem_ball_self rp)
  have p := Real.log_pos one
  have E (w) (hw : w ∈ ball (0:ℂ) r) :
      Real.log ‖f w‖ = Real.log ‖f 0‖ + (L w).re := by
    rw [e w hw,norm_mul,norm_exp,Real.log_mul (zero_lt_one.trans one).ne'
      (Real.exp_pos _).ne',Real.log_exp]
  have b : MapsTo (fun w => -L w) (ball (0:ℂ) r) {v : ℂ | v.re ≤ Real.log ‖f 0‖} := by
    intro w hw
    change (-L w).re ≤ _
    rw [neg_re]
    linarith [E w hw,Real.log_pos (big w hw)]
  have hz' := mem_ball_zero_iff.mpr hz
  have B := borelCaratheodory_zero p dL.neg b rp hz' (by simp [h0])
  rw [Pi.neg_apply,norm_neg] at B
  rw [E z hz']
  refine (add_le_add_right ((re_le_norm _).trans B) _).trans_eq ?_
  have h := sub_pos.mpr hz
  field_simp
  ring

end Schottky
end KiwiLean.R406
