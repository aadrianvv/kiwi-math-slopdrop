import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

namespace KiwiLean.Wave11F
open scoped Matrix BigOperators RealInnerProductSpace
open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def matrixQuad (A : Matrix V V ℝ) (v : EuclideanSpace ℝ V) : ℝ :=
  ⟪v,A.toEuclideanLin v⟫

theorem toEuclidean_eigen {A : Matrix V V ℝ} (hA : A.IsHermitian) (j : V) :
    A.toEuclideanLin (hA.eigenvectorBasis j)=(hA.eigenvalues j) • hA.eigenvectorBasis j := by
  ext i
  exact congrFun (hA.mulVec_eigenvectorBasis j) i

theorem eigen_repr_toEuclidean {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ V) (j : V) :
    hA.eigenvectorBasis.repr (A.toEuclideanLin v) j =
      hA.eigenvalues j * hA.eigenvectorBasis.repr v j := by
  let b := hA.eigenvectorBasis
  let M := A.toEuclideanLin
  have E := congrArg (fun u => b.repr (M u) j) (b.sum_repr v)
  simp only [map_sum, map_smul] at E
  have H (i : V) : M (b i) = hA.eigenvalues i • b i := toEuclidean_eigen hA i
  change _ = _ at E
  rw [WithLp.ofLp_sum,Finset.sum_apply] at E
  simp only [H,map_smul,OrthonormalBasis.repr_self] at E
  have HE :
    (∑ i : V, ((b.repr v i) • (hA.eigenvalues i) • EuclideanSpace.single i (1:ℝ)) j) =
      hA.eigenvalues j * b.repr v j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ h
      simp [h.symm]
    · simp
  exact E.symm.trans HE

theorem matrixQuad_spectral {A : Matrix V V ℝ} (hA : A.IsHermitian) (t : ℝ)
    (v : EuclideanSpace ℝ V) :
    matrixQuad A v-t*⟪v,v⟫ =
      ∑ i : V,(hA.eigenvalues i-t)*(hA.eigenvectorBasis.repr v i)^2 := by
  let b := hA.eigenvectorBasis
  unfold matrixQuad
  rw [←b.repr.inner_map_map v (A.toEuclideanLin v),←b.repr.inner_map_map v v]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [b]
  rw [eigen_repr_toEuclidean hA v i]
  ring

#print axioms matrixQuad_spectral
end KiwiLean.Wave11F
