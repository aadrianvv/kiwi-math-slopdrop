import KiwiLean.PermutationCompression.Wave42_6Main
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ α
local notation "F" => EuclideanSpace ℝ ι

noncomputable def coordinateCompression {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (σ : Equiv.Perm α) : F →L[ℝ] F :=
  b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compression V σ).comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)

omit [DecidableEq α] [DecidableEq ι] in
theorem coordinateCompression_norm {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (σ : Equiv.Perm α) : ‖coordinateCompression b σ‖=‖compression V σ‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compression V σ))
    intro x
    change ‖b.repr (compression V σ (b.repr.symm x))‖ ≤ _
    rw [b.repr.norm_map,← b.repr.symm.norm_map x]
    exact (compression V σ).le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (coordinateCompression b σ))
    intro x
    have H := (coordinateCompression b σ).le_opNorm (b.repr x)
    change ‖b.repr (compression V σ (b.repr.symm (b.repr x)))‖ ≤ _ at H
    simpa only [b.repr.symm_apply_apply,b.repr.norm_map] using H

noncomputable def compressionMatrix {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (σ : Equiv.Perm α) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis (coordinateCompression b σ).toLinearMap

omit [DecidableEq α] in
theorem compressionMatrix_norm {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (σ : Equiv.Perm α) : ‖compressionMatrix b σ‖=‖compression V σ‖ := by
  rw [Matrix.l2_opNorm_def,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearEquiv.trans_apply,compressionMatrix,Matrix.toLin_toMatrix]
  exact coordinateCompression_norm b σ

omit [DecidableEq α] in
theorem compressionMatrix_entry {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (σ : Equiv.Perm α) (i j : ι) :
    compressionMatrix b σ i j =
      ∑ k : α, ((b i : V):E) (σ k)*((b j : V):E) k := by
  rw [compressionMatrix,LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change b.repr (compression V σ (b.repr.symm (EuclideanSpace.single j 1))) i = _
  rw [b.repr_symm_single,b.repr_apply_apply,real_inner_comm,compression_inner,permCoord_inner_sum]

def permutationMatrix (σ : Equiv.Perm α) : Matrix α α ℝ :=
  fun i j => if i=σ j then 1 else 0

noncomputable def frameMatrix {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V) : Matrix α ι ℝ :=
  fun k j => ((b j : V):E) k

theorem compressionMatrix_eq_matrix_product {V : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ V) (σ : Equiv.Perm α) :
    compressionMatrix b σ = (Matrix.transpose (frameMatrix b)) * (permutationMatrix σ * frameMatrix b) := by
  ext i j
  rw [compressionMatrix_entry,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,permutationMatrix,frameMatrix,
    ite_mul,one_mul,zero_mul]
  have Erow (k : α) : (∑ l : α, if k=σ l then ((b j : V):E) l else 0) =
      ((b j : V):E) (σ.symm k) := by
    have H (l : α) : (k=σ l) ↔ l=σ.symm k := by
      constructor
      · intro h
        exact σ.injective (h.symm.trans (σ.apply_symm_apply k).symm)
      · rintro rfl
        exact (σ.apply_symm_apply k).symm
    simp_rw [H]
    simp
  simp_rw [Erow]
  have H := Equiv.sum_comp σ (fun k : α => ((b i : V):E) k * ((b j : V):E) (σ.symm k))
  simpa only [σ.symm_apply_apply] using H

#print axioms compressionMatrix_norm
#print axioms compressionMatrix_eq_matrix_product
end KiwiLean.Wave42_6
