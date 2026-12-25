import KiwiLean.R404.RingGaugeSandwich

/-! # A single round paint in the normalized chart

A relative first-order estimate on the physical disk of radius 20sR is enough
to pull the fixed round disk B(0,10s) through the chart. The inverse is used
only on the unit disk; no global distortion estimate is assumed. -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric

theorem round_anchor (f g : ℂ → ℂ) {R s : ℝ} (rp : 0 < R) (sp : 0 < s)
    (small : 10*s ≤ 1) (gz : g 0 = 0) (gc : ContinuousOn g (closedBall 0 1))
    (inverse : LeftInvOn f g (closedBall 0 1))
    (lin : ∀ z : ℂ, ‖z‖ ≤ 20*s*R →
      |‖f z‖-‖z‖/R| ≤ ‖z‖/R/16) :
    (∀ z : ℂ, ‖z‖ ≤ 3*s*R → ‖f z‖ ≤ 10*s) ∧
    (∀ w : ℂ, ‖w‖ ≤ 10*s → ‖g w‖ < 20*s*R) := by
  constructor
  · intro z hz
    have big := mul_le_mul_of_nonneg_right (show 3*s ≤ 20*s by linarith only [sp]) rp.le
    have bound := (abs_le.mp (lin z (hz.trans big))).2
    have d := (div_le_iff₀ rp).mpr hz
    linarith only [bound,d,sp]
  intro w hw
  apply inside_from_rim f g (‖·‖) (‖·‖) continuous_norm norm_zero gz gc inverse
    (fun t tp v => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg tp])
    (b := 12*s) (by positivity) _ (hw.trans small) (norm_nonneg w)
    (hw.trans_lt (by linarith only [sp]))
  intro z eq
  have bound := (abs_le.mp (lin z eq.le)).1
  rw [eq,mul_div_cancel_right₀ _ rp.ne'] at bound
  linarith only [bound,sp]

#print axioms round_anchor
end KiwiLean.R404.RingTransfer
