import KiwiLean.S0006.GaussianRightInvariant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Connect the measure-preserving row action to the ordinary right
multiplication on the matrix of columns. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators Matrix InnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
set_option linter.unusedSectionVars false

noncomputable def orthogonalMix (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    Matrix J J ℝ := fun i j => u (EuclideanSpace.single i 1) j

lemma orthogonalMix_apply (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) (h : EuclideanSpace ℝ J) (j : J) :
    (u h) j = ∑ i, orthogonalMix u i j * h i := by
  let b := EuclideanSpace.basisFun J ℝ
  have he : (∑ i, h i • EuclideanSpace.single i 1)=h := by
    simpa [b,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using b.toBasis.sum_repr h
  conv_lhs => rw [← he]
  simp [map_sum,map_smul,orthogonalMix,mul_comm]

lemma orthogonalMix_mul_transpose (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    orthogonalMix u * (orthogonalMix u)ᵀ = 1 := by
  ext i j
  have he := u.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply] at he
  simpa [orthogonalMix,Matrix.mul_apply,Matrix.transpose_apply,real_inner_comm,mul_comm,
    EuclideanSpace.inner_single_left,Matrix.one_apply] using he

lemma orthogonalMix_transpose_mul (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    (orthogonalMix u)ᵀ * orthogonalMix u = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl J)).mp (orthogonalMix_mul_transpose u)

theorem rotateRows_eq_matrixSum (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (w : J → EuclideanSpace ℝ I) :
    rotateRows u w = fun j => ∑ i, orthogonalMix u i j • w i := by
  funext j
  ext l
  change (u (toLp 2 (fun i => (w i) l))) j = _
  rw [orthogonalMix_apply]
  simp

lemma orthogonalMix_mulVec_apply (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (h : EuclideanSpace ℝ J) :
    orthogonalMix u *ᵥ (fun j => (u h) j) = fun j => h j := by
  funext j
  have he := u.inner_map_map (EuclideanSpace.single j 1) h
  rw [PiLp.inner_apply] at he
  simpa [orthogonalMix,Matrix.mulVec,dotProduct,real_inner_comm,mul_comm,
    EuclideanSpace.inner_single_left] using he

/-- Right multiplication by the mixing matrix preserves the column law. -/
theorem gaussianColumns_mix_invariant (u : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    (gaussianColumns I J).map (fun w : J → EuclideanSpace ℝ I => fun j => ∑ i, orthogonalMix u i j • w i) =
      gaussianColumns I J := by
  have he : (fun w : J → EuclideanSpace ℝ I => fun j => ∑ i, orthogonalMix u i j • w i) = rotateRows u := by
    funext w
    exact (rotateRows_eq_matrixSum u w).symm
  rw [he,gaussianColumns_rightInvariant]

#print axioms gaussianColumns_mix_invariant
end KiwiLean.S0006
