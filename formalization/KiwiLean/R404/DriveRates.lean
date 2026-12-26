import KiwiLean.R404.DriveEuler

/-! Uniform velocity and Lipschitz estimates for the reverse radial
Loewner equation on each compact subdisk. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {d : ℝ} {z w : ℂ}

theorem speed (t : ℝ) (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖velocity t z‖ ≤ 2/d := by
  rw [velocity,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (radial_bound t dp band)

theorem speed_change (s t : ℝ) (dp : 0 < d) (a : d ≤ 1-‖z‖) (b : d ≤ 1-‖w‖) :
    ‖velocity s z-velocity t w‖ ≤ 4*(‖z-w‖+|s-t|)/d^2 := by
  have eq : velocity s z-velocity t w =
      (z-w)*radial s z + w*(radial s z-radial t w) := by unfold velocity;ring
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have u := mul_le_mul_of_nonneg_left (radial_bound s dp a) (norm_nonneg (z-w))
  have v := (mul_le_of_le_one_left (norm_nonneg (radial s z-radial t w))
    (show ‖w‖ ≤ 1 by linarith)).trans (radial_change s t dp a b)
  refine (add_le_add u v).trans ?_
  have h : d ≤ 1 := by linarith [norm_nonneg z]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (z-w)),abs_nonneg (s-t)]

theorem velocity_rotate (s : ℝ) (z : ℂ) :
    ray s * velocity 0 ((ray s)⁻¹*z) = velocity s z := by
  have ne := norm_ne_zero_iff.mp ((ray_unit s).trans_ne one_ne_zero)
  have e : ray 0 = 1 := by simp [ray_exp]
  have h : radial 0 ((ray s)⁻¹*z) = radial s z := by
    rw [radial,radial,herglotzRieszKernel_def,herglotzRieszKernel_def,
      sub_zero,sub_zero,sub_zero,sub_zero,e,← mul_div_mul_left _ _ ne,mul_add,mul_sub,mul_one,
      mul_inv_cancel_left₀ ne]
  rw [velocity,h,← mul_assoc,mul_inv_cancel_left₀ ne]
  rfl

#print axioms speed_change

end
end KiwiLean.R404.Triangular.Drive
