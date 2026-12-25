import KiwiLean.R404.RingRoundAnchor
import KiwiLean.R404.PivotalLinear

/-! # Both sides of the actual disk-map estimate at a central scale -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R404.RingTransfer KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem round_chart_at_zero {V : Set Site} (D : DiskMap V) {s : ℝ}
    (sp : 0 < s) (ss : 20*s ≤ legRatio) :
    (∀ z : ℂ, ‖z‖ ≤ 3*s*radius V → z ∈ closure (tileRegion V) ∧ ‖D.project z‖ ≤ 10*s) ∧
    (∀ w : ℂ, ‖w‖ ≤ 10*s → ‖D.map w‖ < 20*s*radius V) := by
  have rp := D.pos
  have sm : 10*s ≤ 1 := by unfold legRatio at ss;linarith only [ss]
  have threshold : 20*s*radius V ≤ legRatio*radius V := mul_le_mul_of_nonneg_right ss rp.le
  have lin (z : ℂ) (hx : ‖z‖ ≤ 20*s*radius V) :
      |‖D.project z‖-‖z‖/radius V| ≤ ‖z‖/radius V/16 := by
    have h := (abs_norm_sub_norm_le (D.project z) (z/(radius V:ℂ))).trans
      (show ‖D.project z-z/(radius V:ℂ)‖ ≤ ‖z‖/radius V/16 from
        by simpa only [dist_eq_norm] using (leg_error D (hx.trans threshold)).2.1)
    simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] using h
  obtain ⟨inner,outer⟩ := round_anchor D.project D.map rp sp sm D.zero
    (by simpa only [closure_ball (0:ℂ) one_ne_zero] using D.regular.2) D.left lin
  refine ⟨fun z hz => ⟨subset_closure ?_,inner _ hz⟩,outer⟩
  apply (leg_error D _).1
  exact hz.trans (mul_le_mul_of_nonneg_right (by linarith only [ss,sp]) rp.le)

#print axioms round_chart_at_zero
end KiwiLean.R404.Triangular.PivotalAngle
