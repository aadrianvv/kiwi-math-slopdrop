import KiwiLean.FeigenbaumLimit.Wave11FPerronTelescope
import KiwiLean.FeigenbaumLimit.Wave11FPerronUpper

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum
open scoped Matrix BigOperators RealInnerProductSpace
noncomputable section

theorem abs_quad_le_absVector {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : ∀ i j,0≤A i j) (v : EuclideanSpace ℝ V) :
    |matrixQuad A v|≤matrixQuad A (absVector v) := by
  simp only [matrixQuad,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Matrix.ofLp_toLpLin,Matrix.toLin'_apply,Matrix.mulVec,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro j _
  change |(A i j*v j)*v i|≤(A i j * |v j|) * |v i|
  rw [abs_mul,abs_mul,abs_of_nonneg (h i j)]

theorem eigen_abs_le_topEigen (n : ℕ) (i : Vert n) :
    |(adjacency_hermitian n).eigenvalues i|≤topEigen n := by
  let hA := adjacency_hermitian n
  let v := hA.eigenvectorBasis i
  have H := hA.eigenvectorBasis.toBasis.ne_zero i
  have hv : v≠0 := by simpa only [v,OrthonormalBasis.coe_toBasis] using H
  have hp : 0<⟪v,v⟫ := real_inner_self_pos.mpr hv
  have he : matrixQuad (adjacencyReal n) v=hA.eigenvalues i*⟪v,v⟫ := by
    unfold matrixQuad
    rw [toEuclidean_eigen hA i,real_inner_smul_right]
  have J := (abs_quad_le_absVector (feig_entry_nonneg n) v).trans
    (quad_le_of_spectral_upper hA (topEigen n) (topEigen_upper n) (absVector v))
  rw [he,abs_mul,abs_of_pos hp,absVector_normSq] at J
  exact le_of_mul_le_mul_right J hp

def feigRadius (n : ℕ) : ℝ :=
  ((Finset.univ : Finset (Vert n)).image (fun i => |(adjacency_hermitian n).eigenvalues i|)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem radius_eq_topEigen (n : ℕ) : feigRadius n=topEigen n := by
  unfold feigRadius
  apply le_antisymm
  · obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((Finset.univ : Finset (Vert n)).image (fun i => |(adjacency_hermitian n).eigenvalues i|)) _)
    rw [←he]
    exact eigen_abs_le_topEigen n i
  · obtain ⟨i,hi⟩ := topEigen_attained n
    rw [←hi]
    refine (le_abs_self _).trans (Finset.le_max' _ _ ?_)
    exact Finset.mem_image_of_mem (fun j => |(adjacency_hermitian n).eigenvalues j|) (Finset.mem_univ i)

theorem topEigen_triangle : topEigen 1=2 := by
  let x := topEigen 1
  have H := topEigen_positive_pivots 1
  have hx : 0<x := H.1 0 (by decide)
  have he := H.2.2
  change ((x-2*1^2/x)+x)/2=1+1^2/x at he
  field_simp [hx.ne'] at he
  have P : (x-2)*(x+1)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp P).resolve_right (by linarith))

theorem feigRadius_cubic_bound (n : ℕ) (hn : 1≤n) :
    (feigRadius n)^3 ≤ (4/3:ℝ)*(n:ℝ)*(n+1)*(n+2) := by
  rw [radius_eq_topEigen]
  by_cases h : n=1
  · subst n
    rw [topEigen_triangle]
    norm_num
  have Hn : 2≤n := by omega
  have H := topEigen_le_linear n Hn
  have H₁ : 0<topEigen n := (topEigen_positive_pivots n).1 0 (by omega)
  have ht : (2:ℝ)≤n := by exact_mod_cast Hn
  have E : ((n:ℝ)+1)^3 ≤ (4/3:ℝ)*(n:ℝ)*(n+1)*(n+2) := by
    have H₀ : 0≤((n:ℝ)+3)*((n:ℝ)-1) := mul_nonneg (by positivity) (by linarith)
    have H₃ : 0≤((n:ℝ)+1)*(((n:ℝ)+3)*((n:ℝ)-1)) :=
      mul_nonneg (by positivity) H₀
    nlinarith
  exact (pow_le_pow_left₀ H₁.le H.le _).trans E

theorem feigRadius_sharp_rate (n : ℕ) (hn : 34≤n) :
    |feigRadius n-(2*Real.sqrt n+2)|≤26004/Real.sqrt n := by
  rw [radius_eq_topEigen]
  exact topEigen_sharp_rate n hn

#print axioms feigRadius_cubic_bound
#print axioms feigRadius_sharp_rate
end
end KiwiLean.Wave11F
