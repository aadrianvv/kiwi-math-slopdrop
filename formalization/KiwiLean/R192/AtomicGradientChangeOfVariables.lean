module

public import KiwiLean.R192.AtomicHessianMatrix
public import KiwiLean.R192.AtomicGradientSurjective
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # The actual atomic-gradient change of variables on the regular set -/

namespace KiwiLean.R192.AtomicGradientChangeOfVariables

open Matrix MeasureTheory Set
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicHessianMatrix
  KiwiLean.R192.AtomicGradientGeometry
open scoped ENNReal InnerProductSpace
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def regularSet (a : ι → Vec n) : Set (Vec n) := {x | ∀ i, ⟪a i, x⟫_ℝ ≠ 0}

theorem measurableSet_regularSet (a : ι → Vec n) : MeasurableSet (regularSet a) := by
  classical
  have hs : regularSet a = ⋂ i, {x : Vec n | ⟪a i, x⟫_ℝ ≠ 0} := by
    ext x
    simp [regularSet]
  rw [hs]
  apply MeasurableSet.iInter
  intro i
  exact (isOpen_ne_fun (innerSL ℝ (a i)).continuous continuous_const).measurableSet

theorem hessian_det_eq_matrix (p : ℝ) (a : ι → Vec n) (x : Vec n) :
    (hessian p a x).det = (hessianMatrix p a x).det := by
  have h : (hessian p a x).toLinearMap = Matrix.toEuclideanLin (hessianMatrix p a x) := by
    apply LinearMap.ext
    intro y
    apply WithLp.ofLp_injective
    exact (hessianMatrix_mulVec p a x y).symm
  change LinearMap.det (hessian p a x).toLinearMap = _
  rw [h, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem gradient_change_of_variables_regular {p : ℝ} (hp : 1 < p) (a : ι → Vec n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) (g : Vec n → ℝ≥0∞) :
    (∫⁻ y in gradient p a '' regularSet a, g y) =
      ∫⁻ x in regularSet a, ENNReal.ofReal |(hessianMatrix p a x).det| * g (gradient p a x) := by
  have hd (x : Vec n) (hx : x ∈ regularSet a) :
      HasFDerivWithinAt (gradient p a) (hessian p a x) (regularSet a) x :=
    (gradient_hasFDerivAt p a x hx).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_regularSet a)
    hd (gradient_injective hp a span).injOn]
  simp only [hessian_det_eq_matrix]

end
end KiwiLean.R192.AtomicGradientChangeOfVariables
