import KiwiLean.FeigenbaumLimit.Wave11FRayleigh
import KiwiLean.FeigenbaumLimit.Wave11FRestriction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace KiwiLean.Wave11F
open Matrix
open scoped Matrix BigOperators RealInnerProductSpace
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : A.IsHermitian)

/-- Ignore diagonal loops when using positive entries as graph edges. -/
def positiveGraph (hA : A.IsHermitian) : SimpleGraph V where
  Adj i j := i≠j ∧ 0<A i j
  symm := ⟨by
    intro i j h
    refine ⟨h.1.symm,?_⟩
    have H := congrFun (congrFun hA i) j
    change star (A j i)=A i j at H
    rw [star_trivial] at H
    exact H.symm ▸ h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem eigen_zero_propagates (t : ℝ) (u : EuclideanSpace ℝ V)
    (hu : ∀ i,0≤u i) (hA0 : ∀ i j,0≤A i j)
    (he : A.toEuclideanLin u=t • u) {i j : V} (hij : (positiveGraph hA).Adj i j)
    (hi : u i=0) : u j=0 := by
  have E := congrArg (fun v : EuclideanSpace ℝ V => v i) he
  change (∑ j,A i j * u j)=t*u i at E
  rw [hi,mul_zero] at E
  have J := Finset.single_le_sum (f:=fun j => A i j*u j)
    (fun j (_ : j∈Finset.univ) => mul_nonneg (hA0 i j) (hu j)) (Finset.mem_univ j)
  rw [E] at J
  exact le_antisymm (nonpos_of_mul_nonpos_right J hij.2) (hu j)

theorem nonnegative_eigen_positive (t : ℝ) (u : EuclideanSpace ℝ V)
    (hu : ∀ i,0≤u i) (hA0 : ∀ i j,0≤A i j)
    (he : A.toEuclideanLin u=t • u) (hn : u≠0) (hc : (positiveGraph hA).Connected) (i : V) :
    0<u i := by
  by_contra! h
  have hI : u i=0 := le_antisymm h (hu i)
  clear h
  apply hn
  ext j
  obtain ⟨p⟩ := hc i j
  change u j=0
  induction p with
  | nil => exact hI
  | @cons a b c e p ih => exact ih (eigen_zero_propagates hA t u hu hA0 he e hI)

theorem strict_principal_eigen_upper (t : ℝ)
    (ht : ∀ i,hA.eigenvalues i≤t) (hA0 : ∀ i j,0≤A i j) (hc : (positiveGraph hA).Connected)
    (p : V → Prop) [DecidablePred p] (Hproper : ∃ i,¬p i)
    (hB : (A.submatrix (Subtype.val : {i // p i} → V) Subtype.val).IsHermitian) (j : {i // p i}) :
    hB.eigenvalues j<t := by
  let v := hB.eigenvectorBasis j
  let x := padEuclidean p v
  have HX : x≠0 := by
    intro E
    have HZ : v=0 := padEuclidean_inj p (by simpa only [x,map_zero] using E)
    exact hB.eigenvectorBasis.toBasis.ne_zero j (by simpa only [OrthonormalBasis.coe_toBasis] using HZ)
  have he : matrixQuad A x=hB.eigenvalues j*⟪x,x⟫ := by
    dsimp only [x]
    rw [pad_quad,pad_inner,matrixQuad,toEuclidean_eigen hB j,real_inner_smul_right]
  have hnorm : 0<⟪x,x⟫ := real_inner_self_pos.mpr HX
  have HP := quad_le_of_spectral_upper hA t ht x
  have hlt : hB.eigenvalues j≤t := by
    rw [he] at HP
    exact le_of_mul_le_mul_right HP hnorm
  refine lt_of_le_of_ne hlt ?_
  intro hEQ
  rw [hEQ] at he
  have Habs := abs_eigen_of_top_eigen hA t ht hA0 x he
  have Hn : absVector x≠0 := by
    intro e
    have H := absVector_normSq x
    rw [e,inner_zero_left] at H
    linarith
  obtain ⟨i,hi⟩ := Hproper
  have HH := nonnegative_eigen_positive hA t (absVector x) (fun j => abs_nonneg _) hA0 Habs Hn hc i
  change 0 < |x i| at HH
  dsimp only [x] at HH
  rw [padEuclidean_apply,dite_eq_right hi,abs_zero] at HH
  exact (lt_irrefl _ HH)

#print axioms strict_principal_eigen_upper
end
end KiwiLean.Wave11F
