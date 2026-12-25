import KiwiLean.R398.PeelLocalChart
import KiwiLean.R404.RingLogDistortion
/-! # Two-sided control against every excluded physical point

This uses the original R398 logarithmic lift directly, so the interior
compactness package does not depend on the independent Cardy midpoint
probability-comparison files. The upper growth consequence is the same
classical bound as R398/CardyCore; no new critical exponent is claimed. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem excluded_distortion {V : Set Site} (D : DiskMap V) {b z : ℂ}
    (outside : b ∉ tileRegion V) (hz : ‖z‖ < 1) :
    dist (0:ℂ) b * (1-‖z‖)^(1024:ℝ) ≤ dist (D.map z) b ∧
    dist (D.map z) b ≤ dist (0:ℂ) b * (1-‖z‖)^(-(1024:ℝ)) := by
  obtain ⟨L⟩ := Distortion.lift (b:=b) zero_lt_one D.regular.1
    (D.left.injOn.mono ball_subset_closedBall) (fun w hw eq => outside (eq ▸ D.into hw))
  simpa only [D.zero] using lift_distortion L hz

theorem rough_growth {V : Set Site} (D : DiskMap V) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖D.map w‖ ≤ 2048*radius V*(1-‖w‖)^(-(1024:ℝ)) := by
  obtain ⟨b,hb,eq⟩ := D.nearest_outside 0
  have cmp := D.upper_slope (D.clearance_pos D.origin) (clearance_ball V 0)
  rw [DiskMap.depth,D.back_zero,norm_zero,sub_zero,mul_one,D.deriv_project,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos,inv_mul_le_iff₀ D.pos,eq] at cmp
  have bound : dist (0:ℂ) b ≤ 1024*radius V := by simpa only [mul_comm] using cmp
  have one : 1 ≤ (1-‖w‖)^(-(1024:ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hw) (sub_le_self _ (norm_nonneg _)) (by norm_num)
  exact growth_from_nearest one bound (excluded_distortion D hb hw).2

#print axioms excluded_distortion
#print axioms rough_growth
end KiwiLean.R404.RingTransfer
