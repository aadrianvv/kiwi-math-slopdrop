import KiwiLean.R404.DriveMaps
import KiwiLean.R404.DriveRates

/-! A one-tile Euler step in any fixed angular frame, together with a
uniform speed bound proportional to the elapsed conformal clock. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {u δ : ℝ} (Z : Zoom D E p u δ) {c z : ℂ} {s d : ℝ}

include Z in
theorem frame_euler (tip : D.d = c*ray s) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖frame D E c z - (z - (δ:ℂ)*velocity s z)‖ ≤ 6*u/d^2*δ := by
  let w := (ray s)⁻¹*z
  have n : ‖w‖ = ‖z‖ := by unfold w;rw [norm_mul,norm_inv,ray_unit,inv_one,one_mul]
  have b := zoom_euler Z dp (show d ≤ 1-‖w‖ by rwa [n])
    (by linarith [norm_nonneg z]) fine up
  have f : z-(δ:ℂ)*velocity s z = ray s*(w-(δ:ℂ)*velocity 0 w) := by
    rw [mul_sub,mul_left_comm (ray s) (δ:ℂ),velocity_rotate]
    unfold w
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp ((ray_unit s).trans_ne one_ne_zero))]
  rw [frame_turn D E tip,f,← mul_sub,norm_mul,ray_unit,one_mul]
  exact b

include Z in
theorem frame_speed (tip : D.d = c*ray s) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖frame D E c z - z‖ ≤ 8/d*δ := by
  have p := duration Z.transition
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z-(δ:ℂ)*velocity s z) _).trans
  rw [sub_right_comm z,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg p]
  apply (add_le_add (frame_euler Z tip dp band fine up)
    (mul_le_mul_of_nonneg_left (speed s dp band) p)).trans
  field_simp
  nlinarith only [p,up,fine]

#print axioms frame_euler

end
end KiwiLean.R404.Triangular.Drive
