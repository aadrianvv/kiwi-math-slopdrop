import KiwiLean.R398.PeelRadialLog
import KiwiLean.R398.PeelCoordinate

/-!
# Interior balls and inverse derivative estimates

For z in the domain and h = 1−|p(z)| the disk of radius
(m/1024) h^1024 about z lies in the domain. In the converse
direction each interior ball of radius ρ controls |p'| ρ by
1024 h. Both conclusions use the same no-period estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.DiskMap

open KiwiLean.R404.Triangular Set Filter Metric Real Distortion
open scoped Topology
noncomputable section

variable {V : Set Site} (D : DiskMap V)

def depth (z : ℂ) := 1 - ‖D.project z‖

theorem depth_pos {z : ℂ} (hz : z ∈ tileRegion V) : 0 < D.depth z := by
  have cmp := D.onto hz
  rw [mem_ball,dist_zero_right] at cmp
  exact sub_pos.mpr cmp

theorem lower_ball {z : ℂ} (hz : z ∈ tileRegion V) :
    ball z (radius V / 1024 * D.depth z ^ (1024:ℝ)) ⊆ tileRegion V := by
  intro b hb
  by_contra outside
  obtain ⟨L⟩ := Distortion.lift (b := b) zero_lt_one D.regular.1
    (D.left.injOn.mono ball_subset_closedBall)
    (fun w hw eq => outside (eq ▸ D.into hw))
  have start := L.derivative zero_lt_one
  rw [mul_one,D.extremal] at start
  have endp := L.clearance (z := D.project z) (sub_pos.mp (D.depth_pos hz))
  rw [D.right (subset_closure hz),dist_comm z b] at endp
  exact (mem_ball.mp hb).not_ge ((mul_le_mul_of_nonneg_right
    (by linarith only [start] : radius V/1024 ≤ dist (D.map 0) b)
    (rpow_nonneg (D.depth_pos hz).le (1024:ℝ))).trans endp)

theorem upper_slope {z : ℂ} {ρ : ℝ} (pos : 0 < ρ) (ballIn : ball z ρ ⊆ tileRegion V) :
    ‖deriv D.project z‖ * ρ ≤ 1024 * D.depth z := by
  let b := Complex.exp ((D.project z).arg * Complex.I)
  have bu : ‖b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have near : dist (D.project z) b = D.depth z := by
    have eq : D.project z - b = (((‖D.project z‖-1:ℝ):ℂ))*b := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
      exact congrArg (fun w => w-b) (Complex.norm_mul_exp_arg_mul_I _).symm
    rw [dist_eq_norm,eq,norm_mul,bu,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith only [sub_pos.mp (D.depth_pos (ballIn (mem_ball_self pos)))])]
    unfold depth;ring
  have missing (w : ℂ) (hw : w ∈ ball z ρ) : D.project w ≠ b := by
    intro eq
    have lt := D.onto (ballIn hw)
    rw [mem_ball,eq,dist_zero_right,bu] at lt
    exact lt.false
  obtain ⟨L⟩ := Distortion.lift pos (D.back.1.mono ballIn)
    (D.right.injOn.mono (ballIn.trans subset_closure)) missing
  rw [← near]
  exact L.derivative pos

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.DiskMap
