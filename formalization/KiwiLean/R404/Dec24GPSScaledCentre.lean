import KiwiLean.R404.Dec23EuclideanCellCoordinates
import KiwiLean.R398.ArmDomain

/-! Scale equivalence for literal triangular sites in the Euclidean and
complex charts. The scalar identities are propositional rather than
definitional because complex scalar action and coordinate scalar action
use different implementations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open KiwiLean.R398.Arm

theorem asComplex_real_smul (t : ℝ) (x : PhysicalPlane) :
    asComplex (t • x) = t • asComplex x := by
  apply Complex.ext
  · simp [asComplex,PiLp.smul_apply,smul_eq_mul]
  · simp [asComplex,PiLp.smul_apply,smul_eq_mul]

theorem unscale_actual_center {R : ℝ} (rp : 0<R) (z : Site) :
    R • asComplex (scaledEquilateral R z) = center z := by
  rw [scaledEquilateral,asComplex_real_smul,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  rfl

#print axioms unscale_actual_center
end KiwiLean.R404.Triangular.RecordCross
end
