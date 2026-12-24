import KiwiLean.R398.PeelBanks

/-!
# Flattening the two banks of the disk

At chordal radius r from 1, the vertical coordinate ranges between
±√(r²−r⁴/4). Use it to straighten the circular boundary. The flattened
coordinates separate points of the whole closed disk away from ±1.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Banks

def chord (z : ℂ) := ‖1-z‖

def width (r : ℝ) := √(r^2 - (r^2/2)^2)

def level (z : ℂ) := -z.im / width (chord z)

theorem chord_cont : Continuous chord := by unfold chord;fun_prop

theorem width_cont : Continuous width := by unfold width;fun_prop

theorem width_pos {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 2) : 0 < width r := by
  apply Real.sqrt_pos.mpr
  apply sub_pos.mpr
  apply (sq_lt_sq₀ (by positivity) hr.1.le).mpr
  nlinarith only [hr.1,hr.2]

theorem chord_sq (z : ℂ) : chord z ^ 2 = (1-z.re)^2 + z.im^2 := by
  rw [chord,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.one_re,Complex.sub_im,Complex.one_im]
  ring

theorem chord_norm (z : ℂ) : chord z ^ 2 = 1 - 2*z.re + ‖z‖^2 := by
  rw [chord_sq,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem level_cont : ContinuousOn level {z | chord z ∈ Ioo (0:ℝ) 2} :=
  Complex.continuous_im.neg.continuousOn.div
    (width_cont.comp chord_cont).continuousOn (fun _ hz => (width_pos hz).ne')

theorem level_lt {z : ℂ} (inside : ‖z‖ < 1) : |level z| < 1 := by
  have sm : chord z ^ 2 / 2 < 1 - z.re := by
    rw [chord_norm]
    nlinarith only [inside,norm_nonneg z]
  have lt : z.im^2 < chord z ^ 2 - (chord z ^ 2 / 2) ^ 2 := by
    linarith only [sq_lt_sq₀ (by positivity : 0 ≤ chord z ^ 2/2)
      (by linarith only [sm,sq_nonneg (chord z)] : 0 ≤ 1 - z.re) |>.mpr sm,chord_sq z]
  have le : |z.im| < width (chord z) := by
    rw [width,Real.lt_sqrt (abs_nonneg _),sq_abs]
    exact lt
  rw [level,abs_div,abs_neg,abs_of_pos ((abs_nonneg _).trans_lt le)]
  exact (div_lt_one ((abs_nonneg _).trans_lt le)).mpr le

theorem unit_width {z : ℂ} (hz : ‖z‖ = 1) : width (chord z) = |z.im| := by
  have eq : chord z^2/2 = 1-z.re := by rw [chord_norm,hz];ring
  rw [width,eq,chord_sq,add_sub_cancel_left,Real.sqrt_sq_eq_abs]

theorem level_low {z : ℂ} (hz : ‖z‖ = 1) (positive : 0 < z.im) : level z = -1 := by
  rw [level,unit_width hz,abs_of_pos positive,neg_div,div_self positive.ne']

theorem level_high {z : ℂ} (hz : ‖z‖ = 1) (negative : z.im < 0) : level z = 1 := by
  rw [level,unit_width hz,abs_of_neg negative,div_self (neg_pos.mpr negative).ne']

theorem separate {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hr : chord z ∈ Ioo (0:ℝ) 2)
    (rad : chord z = chord w) (height : level z = level w) : z = w := by
  rw [level,level,← rad] at height
  have im := neg_injective ((div_left_inj' (width_pos hr).ne').mp height)
  have sr := Complex.re_le_norm z |>.trans hz
  have tr := Complex.re_le_norm w |>.trans hw
  have equal := congrArg (fun t : ℝ => t^2) rad
  change chord z^2 = chord w^2 at equal
  rw [chord_sq,chord_sq,im,add_left_inj,sq_eq_sq₀ (sub_nonneg.mpr sr)
    (sub_nonneg.mpr tr)] at equal
  exact Complex.ext (by linarith only [equal]) im

end Banks
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
