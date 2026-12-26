import KiwiLean.R404.DriveHerglotz

/-! The positive boundary measure of a genuine tile transition has
small support. Its mass is exactly the clock increment, so the
logarithmic Loewner defect is charged against clock, not step count. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
variable {u δ : ℝ} (T : Transition u δ) {z : ℂ} {d : ℝ}

include T in
theorem duration : 0 ≤ δ := T.logarithm.mass ▸ measureReal_nonneg

theorem size_log (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖T.logarithm.H z‖ ≤ 2/d*δ := by
  rw [← T.logarithm.representation (by rw [mem_ball,dist_zero_right];linarith)]
  have h := norm_integral_le_of_norm_le_const (μ:=T.logarithm.measure)
    (Eventually.of_forall fun t => radial_bound t dp band)
  rw [T.logarithm.mass] at h
  exact h

theorem log_error (dp : 0 < d) (band : d ≤ 1-‖z‖) :
    ‖T.logarithm.H z - (δ:ℂ)*radial 0 z‖ ≤ 2*u/d^2*δ := by
  have cmp : ∀ᵐ t ∂T.logarithm.measure, ‖radial t z-radial 0 z‖ ≤ 2*u/d^2 := by
    filter_upwards [T.arc.support] with t ht
    apply (radial_change t 0 dp band band).trans
    simp only [sub_self,norm_zero,zero_add,sub_zero]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg d)
  have h := norm_integral_le_of_norm_le_const cmp
  have ok : Integrable (fun t => radial t z) T.logarithm.measure :=
    T.logarithm.integrable_inside (by linarith)
  rw [integral_sub ok (integrable_const _),integral_const,Complex.real_smul,T.logarithm.mass] at h
  have id : (∫ t, radial t z ∂T.logarithm.measure) = T.logarithm.H z :=
    T.logarithm.representation (by rw [mem_ball,dist_zero_right];linarith)
  rwa [id] at h

#print axioms log_error

end
end KiwiLean.R404.Triangular.Drive
