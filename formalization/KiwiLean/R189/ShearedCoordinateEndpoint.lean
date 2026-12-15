module

public import KiwiLean.R189Shears
public import KiwiLean.R189.ShearedNormProduct
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The checked integer shear and its coordinate norm product

Once a Gram–Schmidt flag supplies its diagonal lengths and upper
unitriangular coordinate matrix, no additional shear or inverse bound
is assumed. This is the last matrix estimate of the coarse proof.
-/

namespace KiwiLean.R189.ShearedCoordinateEndpoint

private theorem zero_of_upper {n : ℕ} {U : Mat n ℝ} (upper : UpperUnitriangular U)
    (a b : Fin n) (below : b < a) : U a b = 0 := by
  have h : (U-1) a b = 0 := upper a b (by omega)
  have unequal : a ≠ b := ne_of_gt below
  simpa [Matrix.sub_apply, Matrix.one_apply_ne unequal] using h

theorem exists_integer_shear_coordinate_norm_product {n : ℕ}
    (g : Fin n → ℝ) (U : Mat n ℝ) (upper : UpperUnitriangular U)
    (gPos : ∀ j, 0 < g j) {η : ℝ} (etaNonneg : 0 ≤ η)
    (ratioBound : ∀ a b, a ≤ b → g a / g b ≤ η) :
    ∃ (Z : Mat n ℤ) (W V : Mat n ℝ), UpperUnitriangular Z ∧ Z.det = 1 ∧
      U * Z.map ((↑) : ℤ → ℝ) = W ∧ W * V = 1 ∧ V * W = 1 ∧
      ∀ i, ‖(WithLp.toLp 2 fun a => g a * W a i : EuclideanSpace ℝ (Fin n))‖ *
        ‖(WithLp.toLp 2 fun b => V i b / g b : EuclideanSpace ℝ (Fin n))‖ ≤
        4 * (n : ℝ) * ((n : ℝ)+1)^10 * η := by
  obtain ⟨Z,A,B,zUpper,zDet,_,_, product,wUpper,vUpper,invRight,invLeft,wBound,vBound⟩ :=
    integerShearConditioning U upper
  refine ⟨Z, (1+A)*(1+B), (1-B)*(1-A), zUpper, zDet, product, invRight, invLeft, ?_⟩
  intro i
  have h := ShearedNormProduct.coordinate_norm_product_le i g _ _ gPos
    (by positivity) etaNonneg (zero_of_upper wUpper) (zero_of_upper vUpper)
    wBound vBound ratioBound
  convert h using 1
  ring

end KiwiLean.R189.ShearedCoordinateEndpoint
