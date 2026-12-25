import KiwiLean.R398.PeelRadialLog
/-! # Two-sided scale distortion for an omitted point using the native logarithmic lift -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R398.Arm.Transform.Stop.Peel
theorem lift_distortion {f : ℂ → ℂ} {b z : ℂ} (L : Distortion.LogLift f b 0 1)
    (hz : ‖z‖ < 1) :
    dist (f 0) b * (1-‖z‖)^(1024:ℝ) ≤ dist (f z) b ∧
    dist (f z) b ≤ dist (f 0) b * (1-‖z‖)^(-(1024:ℝ)) := by
  refine ⟨L.clearance hz,?_⟩
  have cmp := (Complex.re_le_norm _).trans (L.change hz)
  rw [Complex.sub_re] at cmp
  rw [dist_eq_norm,dist_eq_norm,← L.value _ (mem_ball_zero_iff.mpr hz),
    ← L.value _ (mem_ball_self zero_lt_one),Complex.norm_exp,Complex.norm_exp,
    Real.rpow_def_of_pos (sub_pos.mpr hz),← Real.exp_add,Real.exp_le_exp]
  linarith only [cmp]

theorem growth_from_nearest {z b : ℂ} {r a : ℝ} (one : 1 ≤ a)
    (bound : dist (0:ℂ) b ≤ 1024*r) (bd : dist z b ≤ dist (0:ℂ) b*a) :
    ‖z‖ ≤ 2048*r*a := by
  have lo := mul_le_mul_of_nonneg_right bound (zero_le_one.trans one)
  have pay := le_mul_of_one_le_right (dist_nonneg (x:=(0:ℂ)) (y:=b)) one
  have tri := dist_triangle z b 0
  rw [dist_zero_right,dist_comm b 0] at tri
  linarith only [lo,pay,bd,tri]

#print axioms lift_distortion
#print axioms growth_from_nearest
end KiwiLean.R404.RingTransfer
