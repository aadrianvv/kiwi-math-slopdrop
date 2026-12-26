import KiwiLean.R398.PeelEndpointSign
import KiwiLean.R398.PeelChord

/-! Stability of the radial Loewner kernel in its driving angle and
in the interior point on a compact disk. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def radial (t : ℝ) (z : ℂ) := herglotzRieszKernel 0 z (ray t)

variable {z w : ℂ} {d : ℝ}

theorem gap (z : ℂ) (t : ℝ) : 1-‖z‖ ≤ ‖ray t-z‖ := by
  simpa only [ray_unit] using norm_sub_norm_le (ray t) z

theorem radial_bound (t : ℝ) (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖radial t z‖ ≤ 2/d := by
  rw [radial,herglotzRieszKernel_def,sub_zero,sub_zero,norm_div]
  exact div_le_div₀ (by norm_num)
    ((norm_add_le _ _).trans (by linarith only [ray_unit t,band,dp])) dp (band.trans (gap z t))

theorem radial_change (s t : ℝ) (dp : 0 < d) (a : d ≤ 1-‖z‖) (b : d ≤ 1-‖w‖) :
    ‖radial s z-radial t w‖ ≤ 2*(‖z-w‖+|s-t|)/d^2 := by
  have p := a.trans (gap z s)
  have q := b.trans (gap w t)
  have x := norm_ne_zero_iff.mp (dp.trans_le p).ne'
  have y := norm_ne_zero_iff.mp (dp.trans_le q).ne'
  have eq : radial s z-radial t w =
      2*((z-w)*ray s + z*(ray t-ray s))/((ray s-z)*(ray t-w)) := by
    simp only [radial,herglotzRieszKernel_def,sub_zero]
    field_simp
    ring
  have m : ‖ray t-ray s‖ ≤ |s-t| := by
    rw [norm_sub_rev,← dist_eq_norm]
    exact Boundary.upper s t
  rw [eq,norm_div,norm_mul,Complex.norm_ofNat,norm_mul]
  apply div_le_div₀ (by positivity) _ (by positivity)
    (by simpa only [pow_two] using mul_le_mul p q dp.le (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,ray_unit,mul_one]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans m)

#print axioms radial_change

end
end KiwiLean.R404.Triangular.Drive
