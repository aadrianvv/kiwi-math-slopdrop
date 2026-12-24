module

public import KiwiLean.SpeyerP2bcSupport.ActualDegree
public import KiwiLean.SpeyerP2bcSupport.P2bRankDual
public import KiwiLean.SpeyerP2bcSupport.P2bRankTopComplete

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem coeff_mul_sub_one_of_degree_bounds {R : Type*} [Semiring R] (P Q : R[X])
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    (P*Q).coeff (a+b-1) = P.coeff (a-1)*Q.coeff b + P.coeff a*Q.coeff (b-1) := by
  rw [coeff_mul]
  let S : Finset (ℕ×ℕ) := {(a-1,b),(a,b-1)}
  have HS : S ⊆ Finset.HasAntidiagonal.antidiagonal (a+b-1) := by
    intro k hk
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> apply Finset.HasAntidiagonal.mem_antidiagonal.mpr <;> dsimp <;> omega
  rw [←Finset.sum_subset HS]
  · have H : (a-1,b) ≠ (a,b-1) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    exact Finset.sum_pair H
  · intro k hk hkn
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases h : a < k.1
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt h),zero_mul]
    by_cases h' : b < k.2
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h'),mul_zero]
    exfalso
    apply hkn
    have K : k.1=a-1 ∧ k.2=b ∨ k.1=a ∧ k.2=b-1 := by omega
    rcases K with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hl hr))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext hl hr))

theorem nominal_penultimate_of_rank_orientation {E : Type*} [Finite E] (M : Matroid E)
    (h : ∀ N : Matroid E, N.eRank.toNat ≤ N✶.eRank.toNat → 2 ≤ N.eRank.toNat →
      0 ≤ (actualG N).coeff (N.eRank.toNat-1))
    (hr : 2 ≤ min M.eRank.toNat M✶.eRank.toNat) :
    0 ≤ (actualG M).coeff (min M.eRank.toNat M✶.eRank.toNat-1) := by
  by_cases hm : M.eRank.toNat ≤ M✶.eRank.toNat
  · rw [min_eq_left hm] at hr ⊢
    exact h M hm hr
  · have H : M✶.eRank.toNat ≤ M.eRank.toNat := le_of_lt (lt_of_not_ge hm)
    rw [min_eq_right H] at hr ⊢
    rw [← actualG_dual_for_penultimate M]
    exact h M✶ (by simpa using H) hr

#print axioms nominal_penultimate_of_rank_orientation
#print axioms coeff_mul_sub_one_of_degree_bounds
end KiwiLean.Speyer.Structure.Cells
