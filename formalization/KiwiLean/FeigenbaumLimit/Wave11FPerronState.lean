import KiwiLean.FeigenbaumLimit.Wave11FPerronBridge
import KiwiLean.FeigenbaumLimit.Wave11FStructure
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum SimpleGraph
open scoped Matrix RealInnerProductSpace
noncomputable section

theorem feig_posGraph_connected (n : ℕ) : (positiveGraph (adjacency_hermitian n)).Connected := by
  apply (connected_pathGraph_add_one (2^n)).mono
  intro i j h
  have E := pathGraph_adj.mp h
  refine ⟨fun h => ?_,?_⟩
  · subst j
    omega
  · rw [adjacencyReal_entry]
    have H : Adj n i.val j.val := by
      apply (adj_dyadic n i.val j.val).mpr
      rcases E with H|H
      · exact ⟨0,Nat.zero_le _,i.val,Or.inl ⟨by simp,by simpa using H.symm⟩⟩
      · exact ⟨0,Nat.zero_le _,j.val,Or.inr ⟨by simp,by simpa using H.symm⟩⟩
    simp [entry,H]

theorem feig_entry_nonneg (n : ℕ) (i j : Vert n) : 0≤adjacencyReal n i j := by
  rw [adjacencyReal_entry]
  unfold entry
  split <;> norm_num

def topEigen (n : ℕ) : ℝ := ((Finset.univ : Finset (Vert n)).image (adjacency_hermitian n).eigenvalues).max'
  (Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem topEigen_upper (n : ℕ) (i : Vert n) :
    (adjacency_hermitian n).eigenvalues i≤topEigen n :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem topEigen_attained (n : ℕ) : ∃ i,(adjacency_hermitian n).eigenvalues i=topEigen n := by
  unfold topEigen
  exact let ⟨i,_,h⟩ := Finset.mem_image.mp (Finset.max'_mem _ _); ⟨i,h⟩

theorem topEigen_positive_vector (n : ℕ) :
    ∃ v : EuclideanSpace ℝ (Vert n), (∀ i,0<v i) ∧ (adjacencyReal n).toEuclideanLin v=topEigen n • v := by
  obtain ⟨i,hi⟩ := topEigen_attained n
  let hA := adjacency_hermitian n
  let u := hA.eigenvectorBasis i
  have he : matrixQuad (adjacencyReal n) u=topEigen n*⟪u,u⟫ := by
    unfold matrixQuad
    rw [toEuclidean_eigen hA i,hi,real_inner_smul_right]
  let v := absVector u
  have H := abs_eigen_of_top_eigen hA (topEigen n) (topEigen_upper n) (feig_entry_nonneg n) u he
  have hv : v≠0 := by
    intro e
    have H := absVector_normSq u
    change ⟪v,v⟫=⟪u,u⟫ at H
    rw [e,inner_zero_left] at H
    have he := hA.eigenvectorBasis.toBasis.ne_zero i
    have hne : u≠0 := by simpa only [u,OrthonormalBasis.coe_toBasis] using he
    linarith [real_inner_self_pos.mpr hne]
  exact ⟨v,nonnegative_eigen_positive hA _ v (fun j => abs_nonneg _) (feig_entry_nonneg n) H hv
    (feig_posGraph_connected n),H⟩

theorem equations_topEigen (n : ℕ) :
    ∃ u : ℕ → ℝ, (∀ i≤2^n,0<u i) ∧ Equations n (topEigen n) (topEigen n) 1 u := by
  obtain ⟨v,hv,he⟩ := topEigen_positive_vector n
  use extend (fun i => v i)
  constructor
  · intro i hi
    rw [extend_of_le _ _ hi]
    exact hv _
  · intro i hi
    have H := congrFun (congrArg (WithLp.ofLp (p:=2)) he) ⟨i,by omega⟩
    change (adjacencyReal n).mulVec (fun i => v i) ⟨i,by omega⟩=topEigen n*v ⟨i,by omega⟩ at H
    rw [mulVec_eq_neighbors,neighbors_eq_residual_add] at H
    simpa [extend_of_le _ _ hi] using H.symm

def stepState (y d : ℝ) : ℝ×ℝ := (y-2*d^2/y,1+d^2/y)

def iterState (x y d : ℝ) : ℕ → ℝ×ℝ
  | 0 => (y,d)
  | j+1 => iterState x (stepState y d).1 (stepState y d).2 j

theorem iterState_succ_right (x y d : ℝ) (j : ℕ) :
    iterState x y d (j+1)=stepState (iterState x y d j).1 (iterState x y d j).2 := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [iterState,ih (stepState y d).1 (stepState y d).2]
    rfl

theorem iterState_start (x : ℝ) (j : ℕ) : iterState x x 1 j=state x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterState_succ_right,ih]
    rfl

theorem positive_equations_state (n : ℕ) (x y d : ℝ) (u : ℕ → ℝ)
    (hu : ∀ i≤2^n,0<u i) (hd : 0<d) (he : Equations n x y d u) :
    (∀ i<n,0<(iterState x y d i).1) ∧
    0<(iterState x y d n).2 ∧ ((iterState x y d n).1+x)/2=(iterState x y d n).2 := by
  induction n generalizing y d u with
  | zero =>
    have H := he 0 (by decide)
    have J := he 1 (by decide)
    simp [KiwiLean.Feigenbaum.residual,near] at H J
    have h₀ := hu 0 (by decide)
    have h₁ := hu 1 (by decide)
    have E : y+x=2*d := by
      have K : (y+x)*(u 0+u 1)=2*d*(u 0+u 1) := by linear_combination 2*H+2*J
      exact mul_right_cancel₀ (by positivity : u 0+u 1≠0) K
    exact ⟨fun i hi => (Nat.not_lt_zero _ hi).elim,hd,by change (y+x)/2=d; linarith⟩
  | succ n ih =>
    have H := (layer_split n x y d u he).1 0 (by positivity)
    have HP : 0<2^n := by positivity
    have HP' := powNext n
    have h₁ := hu 1 (by omega)
    have h₀ := hu 0 (by omega)
    have h₂ := hu 2 (by omega)
    have Hpos : 0<y*u 1 := by rw [H]; exact mul_pos hd (add_pos h₀ h₂)
    have hy : 0<y := pos_of_mul_pos_left Hpos h₁.le
    have hu' (i : ℕ) (hi : i≤2^n) : 0<u (2*i) := hu _ (by rw [powNext]; omega)
    have hd' : 0<(stepState y d).2 := by unfold stepState; positivity
    obtain ⟨hP,hD,hE⟩ := ih (stepState y d).1 (stepState y d).2 (fun i => u (2*i)) hu' hd'
      (equations_reduce n hy.ne' he)
    refine ⟨?_,hD,hE⟩
    intro i hi
    cases i with
    | zero => exact hy
    | succ i => exact hP i (by omega)

theorem topEigen_positive_pivots (n : ℕ) :
    (∀ j<n,0<(state (topEigen n) j).1) ∧
    0<(state (topEigen n) n).2 ∧ ((state (topEigen n) n).1+topEigen n)/2=(state (topEigen n) n).2 := by
  obtain ⟨u,hu,he⟩ := equations_topEigen n
  simpa only [iterState_start] using positive_equations_state n (topEigen n) (topEigen n) 1 u hu (by norm_num) he

#print axioms topEigen_positive_pivots
end
end KiwiLean.Wave11F
