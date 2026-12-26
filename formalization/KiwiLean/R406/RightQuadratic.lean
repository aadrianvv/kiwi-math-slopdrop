import KiwiLean.R406.FactorBound
import Mathlib.Analysis.Complex.Schwarz

/-! A disk logarithm with bounded real part is uniformly close to its linear term on fixed subdisks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)

theorem quadratic_error {f : ℂ → ℂ} {M R : ℝ} (p : 0 < R)
    (d : DifferentiableOn ℂ f (ball 0 R)) (e : f 0 = 0)
    (b : MapsTo f (ball 0 R) (closedBall 0 M)) {z : ℂ} (hz : ‖z‖ < R) :
    ‖f z - z * deriv f 0‖ ≤ (2*M/R^2)*‖z‖^2 := by
  let F : ℂ → ℂ := fun w => f w - w * deriv f 0
  have E : F 0 = 0 := by simp [F,e]
  have db := Complex.norm_deriv_le_div_of_mapsTo_ball d (by rwa [e]) p (R₂:=M)
  have m : MapsTo F (ball 0 R) (closedBall (F 0) (2*M)) := by
    intro w hw
    rw [E,mem_closedBall_zero_iff]
    have a := mem_closedBall_zero_iff.mp (b hw)
    have l := (div_mul_cancel₀ M p.ne')
    have t := (mul_le_mul (mem_ball_zero_iff.mp hw).le db (norm_nonneg _) p.le)
    rw [mul_comm R,l] at t
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith
  have D : DifferentiableOn ℂ F (ball 0 R) := d.sub (by fun_prop)
  have a := (d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self p))).hasDerivAt
  have B := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) D m
    (by simpa only [E,sub_zero,pow_one,e,smul_eq_mul,F] using a.isLittleO.norm_right)
    (mem_ball_zero_iff.mpr hz)
  rw [E,dist_zero_right,dist_zero_right] at B
  exact B.trans_eq (by norm_num; ring)

end PositiveRoots
end KiwiLean.R406
