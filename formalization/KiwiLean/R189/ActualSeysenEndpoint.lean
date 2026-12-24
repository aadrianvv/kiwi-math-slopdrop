import KiwiLean.R189.GramSchmidtCoordinates
import KiwiLean.R189.LatticeGaussianPoisson
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The coarse Seysen endpoint for an actual lattice Gram–Schmidt flag

An integer shear changes the lattice basis itself. The proposed
reciprocal row is proved to be the true dual basis vector by evaluating
its inner products with the changed lattice basis.
-/

namespace KiwiLean.R189.ActualSeysenEndpoint

open GramSchmidtCoordinates ShearedCoordinateEndpoint LatticeGaussianPoisson
open Module Matrix
open scoped InnerProductSpace BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

def shearBasis (b : Basis (Fin n) ℤ L) (Z : Mat n ℤ) (det : Z.det = 1) :
    Basis (Fin n) ℤ L :=
  b.map (Z.toLinearEquiv b (det ▸ isUnit_one))

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem shearBasis_apply (b : Basis (Fin n) ℤ L) (Z : Mat n ℤ) (det : Z.det = 1) (j : Fin n) :
    ((shearBasis b Z det j : L) : E) = ∑ k, (Z k j : ℝ) • (b k : E) := by
  have lhs : shearBasis b Z det j = ∑ k, Z k j • b k := by
    simp only [shearBasis, Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
  rw [lhs]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]

theorem exists_actual_sheared_basis (b : Basis (Fin n) ℤ L) {η : ℝ}
    (ηNonneg : 0 ≤ η)
    (ratio : ∀ a c, a ≤ c → length (b.ofZLatticeBasis ℝ) a / length (b.ofZLatticeBasis ℝ) c ≤ η) :
    ∃ c : Basis (Fin n) ℤ L, ∀ j, ‖(c j:E)‖ * ‖dualAmbientBasis c j‖ ≤
      4 * (n:ℝ) * ((n:ℝ)+1)^10 * η := by
  let bR := b.ofZLatticeBasis ℝ
  let g := length bR
  let O := frame bR
  obtain ⟨Z,W,V,_,det,transform,_,inv,control⟩ :=
    exists_integer_shear_coordinate_norm_product g (coefficient bR)
      (coefficient_upper bR) (length_pos bR) ηNonneg ratio
  let c := shearBasis b Z det
  have coordinate (a j : Fin n) : O.repr (c j:E) a = g a * W a j := by
    rw [show (c j:E) = ∑ k, (Z k j : ℝ) • (b k:E) from shearBasis_apply b Z det j]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← transform, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (Z k j:ℝ) * O.repr (b k:E) a = g a * (coefficient bR a k * (Z k j:ℝ))
    have h := repr_eq_length_mul bR a k
    change O.repr (bR k) a = g a * coefficient bR a k at h
    rw [show (b k:E) = bR k from (b.ofZLatticeBasis_apply ℝ L k).symm, h]
    ring
  let p (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a => g a * W a j)
  let q (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a => V j a / g a)
  have pEq (j : Fin n) : O.repr (c j:E) = p j := by
    ext a
    exact coordinate a j
  have hentry (j k : Fin n) : (V*W) j k = (if j=k then 1 else 0) := by
    rw [inv, Matrix.one_apply]
  have qEq (j : Fin n) : O.repr (dualAmbientBasis c j) = q j := by
    let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a=b)
    let x := O.repr.symm (q j)
    have qCoord (a : Fin n) : O.repr x a = V j a / g a := by simp [x,q]
    suffices x = dualAmbientBasis c j by
      simpa [x] using congrArg O.repr this.symm
    apply (dualAmbientBasis c).repr.injective
    ext k
    unfold dualAmbientBasis
    rw [Basis.repr_self, Finsupp.single_apply, LinearMap.BilinForm.dualBasis_repr_apply]
    have hpair : ⟪x,(c k:E)⟫_ℝ = (V*W) j k := by
      rw [← O.sum_inner_mul_inner, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro a _
      rw [real_inner_comm (O a) x, ← O.repr_apply_apply, ← O.repr_apply_apply,
        qCoord, coordinate]
      rw [← mul_assoc, div_mul_cancel₀ _ (show g a ≠ 0 from (length_pos bR a).ne')]
    change ⟪x,(c.ofZLatticeBasis ℝ) k⟫_ℝ = _
    rw [c.ofZLatticeBasis_apply ℝ L, hpair, hentry]
    by_cases eq : j=k <;> simp [eq]
  refine ⟨c, fun j => ?_⟩
  have normP : ‖(c j:E)‖ = ‖p j‖ := by rw [← pEq]; simp
  have normQ : ‖dualAmbientBasis c j‖ = ‖q j‖ := by rw [← qEq]; simp
  rw [normP, normQ]
  exact control j

end

end KiwiLean.R189.ActualSeysenEndpoint
