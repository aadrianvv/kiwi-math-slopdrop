import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/-! An actual point on each cap ray inside the translated ball, with
linear outer-radius gain uniformly to fifty radii. -/
set_option autoImplicit false
namespace KiwiLean.S0003
open Metric
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem cap_ray_hits_second_ball {θ e:H} (unitθ:‖θ‖=1) (close:dist θ e ≤ 1/50)
    {t:ℝ} (t0:0≤t) (t4:t≤50) :
    (1+49*t/50) • θ ∈ closedBall (t • e) 1 := by
  change dist _ _ ≤ 1
  rw [dist_eq_norm]
  have eq:(1+49*t/50) • θ - t • e = (1-t/50) • θ + t • (θ-e) := by module
  rw [eq]
  calc
    _ ≤ ‖(1-t/50) • θ‖ + ‖t • (θ-e)‖ := norm_add_le .. 
    _ = 1-t/50+t*dist θ e := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg t0,
        abs_of_nonneg (by linarith : 0 ≤ 1-t/50),unitθ,mul_one,dist_eq_norm]
    _ ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left close t0]

omit [NormedSpace ℝ H] in
theorem separated_unit_kernel_bound {x y a b:H} {β:ℕ} (bp:0<β)
    (hx:x∈closedBall a 1) (hy:y∈closedBall b 1) (far:4≤dist a b):
    (dist x y ^ β)⁻¹ ≤ 1/2 := by
  have triangle:=dist_triangle4 a x y b
  rw [dist_comm a x] at triangle
  have d2:(2:ℝ)≤dist x y:=by
    linarith only [triangle,far,(Metric.mem_closedBall.mp hx),(Metric.mem_closedBall.mp hy)]
  have p : dist x y ≤ dist x y ^ β := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1≤dist x y) bp)
  have dp:0<dist x y^β:=by linarith
  apply (inv_le_iff_one_le_mul₀ dp).mpr
  linarith

#print axioms cap_ray_hits_second_ball
#print axioms separated_unit_kernel_bound
end KiwiLean.S0003
