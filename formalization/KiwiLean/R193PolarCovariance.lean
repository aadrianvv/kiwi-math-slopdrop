import KiwiLean.R193LatticeNormalization
import KiwiLean.R193ProductEndpoint
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# R193: the polar volume product is unchanged by the lattice coordinates

For an invertible real coordinate map \(A\), the defining pairing
gives \((A K)^\circ = (A^{\mathsf T})^{-1}(K^\circ)\). The two
Lebesgue factors are therefore \(|\det A|\) and its reciprocal.
Cancellation is performed in extended nonnegative real volume,
without imposing a compactness or positivity hypothesis on the set.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace KiwiLean.R193PolarCovariance

open R193UpperCollision (Space evaluation dotBilin dotBilin_nondegenerate closedPolar)
open R193LatticeNormalization (coordinateChange normalizedBody)
open R193ProductEndpoint (ReverseVolumeProductBound)

variable {n : ℕ}

/-- Regard a normal as its linear functional on points using the
literal dot pairing that defines the archive's polar. -/
private def normalToDual : Space n ≃ₗ[ℝ] Module.Dual ℝ (Space n) :=
  (dotBilin (n := n)).flip.toDual (dotBilin_nondegenerate (n := n)).flip

/-- The transpose with respect to the actual Euclidean pairing, defined
without treating the sup-norm coordinate type as an inner-product space. -/
def transposeCoordinates (e : Space n ≃ₗ[ℝ] Space n) : Space n ≃ₗ[ℝ] Space n :=
  (normalToDual.trans e.dualMap).trans normalToDual.symm

theorem evaluation_transposeCoordinates (e : Space n ≃ₗ[ℝ] Space n) (x u : Space n) :
    evaluation x (transposeCoordinates e u) = evaluation (e x) u := by
  change normalToDual (transposeCoordinates e u) x = normalToDual u (e x)
  simp only [transposeCoordinates, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]

theorem det_transposeCoordinates (e : Space n ≃ₗ[ℝ] Space n) :
    (transposeCoordinates e).toLinearMap.det = e.toLinearMap.det := by
  have conjugacy : LinearEquiv.det (transposeCoordinates e) = LinearEquiv.det e.dualMap :=
    LinearEquiv.det_conj e.dualMap normalToDual.symm
  rw [← LinearEquiv.coe_det, conjugacy, LinearEquiv.coe_det]
  exact LinearMap.det_dualMap e.toLinearMap

/-- Polar covariance is a preimage under the transpose, not an image
under the original lattice map. No symmetry or convexity is needed. -/
theorem closedPolar_image_eq_preimage_transpose (e : Space n ≃ₗ[ℝ] Space n) (K : Set (Space n)) :
    closedPolar (e '' K) = transposeCoordinates e ⁻¹' closedPolar K := by
  ext u
  change (∀ x ∈ e '' K, evaluation x u ≤ 1) ↔
    (∀ x ∈ K, evaluation x (transposeCoordinates e u) ≤ 1)
  simp only [Set.forall_mem_image, evaluation_transposeCoordinates]

theorem volume_polar_image (e : Space n ≃ₗ[ℝ] Space n) (K : Set (Space n)) :
    volume (closedPolar (e '' K)) =
      (ENNReal.ofReal |e.toLinearMap.det|)⁻¹ * volume (closedPolar K) := by
  rw [closedPolar_image_eq_preimage_transpose, Measure.addHaar_preimage_linearEquiv volume,
    LinearEquiv.det_coe_symm, det_transposeCoordinates, abs_inv,
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr e.isUnit_det'.ne_zero)]

/-- The actual polar volume product is invariant under every invertible
linear coordinate change, including the chosen full-rank lattice basis. -/
theorem volume_product_image (e : Space n ≃ₗ[ℝ] Space n) (K : Set (Space n)) :
    volume (e '' K) * volume (closedPolar (e '' K)) = volume K * volume (closedPolar K) := by
  let d := ENNReal.ofReal |e.toLinearMap.det|
  have primal : volume (e '' K) = d * volume K := Measure.addHaar_image_linearMap volume e.toLinearMap K
  have dual := volume_polar_image e K
  change volume (closedPolar (e '' K)) = d⁻¹ * volume (closedPolar K) at dual
  have dNeZero : d ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr e.isUnit_det'.ne_zero)
  have dNeTop : d ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [primal, dual]
  calc
    _ = (d * d⁻¹) * (volume K * volume (closedPolar K)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel dNeZero dNeTop, one_mul]

/-- The checked covariance lets applications state the external
reverse-volume inequality directly on the original lattice body. -/
theorem reverseVolumeProduct_normalized_iff (L : Submodule ℤ (Space n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (K : Set (Space n)) :
    ReverseVolumeProductBound (normalizedBody L K) ↔ ReverseVolumeProductBound K := by
  unfold ReverseVolumeProductBound normalizedBody
  rw [volume_product_image]

#print axioms det_transposeCoordinates
#print axioms closedPolar_image_eq_preimage_transpose
#print axioms volume_product_image
#print axioms reverseVolumeProduct_normalized_iff

end KiwiLean.R193PolarCovariance
