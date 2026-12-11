import KiwiLean.FeigenbaumLimit.Wave11FQuadratic

namespace KiwiLean.Wave11F
open Matrix
open scoped Matrix BigOperators RealInnerProductSpace
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : A.IsHermitian) (t : ℝ)

theorem quad_le_of_spectral_upper (ht : ∀ i,hA.eigenvalues i≤t) (v : EuclideanSpace ℝ V) :
    matrixQuad A v≤t*⟪v,v⟫ := by
  apply sub_nonpos.mp
  rw [matrixQuad_spectral hA]
  exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht i)) (sq_nonneg _))

theorem eigen_of_quad_eq (ht : ∀ i,hA.eigenvalues i≤t) (v : EuclideanSpace ℝ V)
    (he : matrixQuad A v=t*⟪v,v⟫) :
    A.toEuclideanLin v=t • v := by
  let b := hA.eigenvectorBasis
  let f i := (hA.eigenvalues i-t)*(b.repr v i)^2
  have H (i : V) : f i≤0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht i)) (sq_nonneg _)
  have he' : (∑ i,f i)=0 := by
    change (∑ i,(hA.eigenvalues i-t)*(b.repr v i)^2)=0
    rw [←matrixQuad_spectral hA,he,sub_self]
  apply b.repr.injective
  ext i
  have hf : f i=0 := by
    by_contra hn
    have Hlt := Finset.sum_neg' (fun j (_ : j∈Finset.univ) => H j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (H i) hn⟩
    rw [he'] at Hlt
    linarith
  change b.repr (A.toEuclideanLin v) i=b.repr (t • v) i
  rw [map_smul]
  change hA.eigenvectorBasis.repr (A.toEuclideanLin v) i=t*hA.eigenvectorBasis.repr v i
  rw [eigen_repr_toEuclidean hA v i]
  rcases mul_eq_zero.mp hf with h|h
  · rw [sub_eq_zero.mp h]
  · have HZ := sq_eq_zero_iff.mp h
    change hA.eigenvectorBasis.repr v i=0 at HZ
    rw [HZ,mul_zero,mul_zero]

def absVector (u : EuclideanSpace ℝ V) : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i => |u i|)

omit [DecidableEq V] in
theorem absVector_normSq (v : EuclideanSpace ℝ V) :
    ⟪absVector v,absVector v⟫=⟪v,v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change |v i| * |v i|=v i*v i
  simpa only [←sq] using sq_abs (v i)

theorem quad_abs_mono (h : ∀ i j,0≤A i j) (v : EuclideanSpace ℝ V) :
    matrixQuad A v≤matrixQuad A (absVector v) := by
  simp only [matrixQuad,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Matrix.ofLp_toLpLin,Matrix.toLin'_apply]
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  change (A i j*v j)*v i≤(A i j * |v j|) * |v i|
  have H := mul_le_mul_of_nonneg_left (le_abs_self (v j*v i)) (h i j)
  rwa [abs_mul,←mul_assoc,←mul_assoc] at H

theorem abs_eigen_of_top_eigen (ht : ∀ i,hA.eigenvalues i≤t) (h : ∀ i j,0≤A i j)
    (v : EuclideanSpace ℝ V) (he : matrixQuad A v=t*⟪v,v⟫) :
    A.toEuclideanLin (absVector v)=t • absVector v := by
  apply eigen_of_quad_eq hA t ht
  apply le_antisymm (quad_le_of_spectral_upper hA t ht _)
  rw [absVector_normSq,←he]
  exact quad_abs_mono h v

#print axioms abs_eigen_of_top_eigen
end
end KiwiLean.Wave11F
