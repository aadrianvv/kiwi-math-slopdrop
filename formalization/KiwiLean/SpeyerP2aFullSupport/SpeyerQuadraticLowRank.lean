module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticNormalize

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem hOrder_degree_le {n : ℕ} (M : Matroid (Fin (n+2))) (T : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) : (hOrderPoly M T s).natDegree ≤ (orderA M s).card := by
  unfold hOrderPoly
  refine (natDegree_mul_le.trans ?_)
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have H (k : Fin (n+2)) :
      (hFactor (T (s k)) (orderBasisFlag M s k) (decide (k.val=n+1))).natDegree ≤
        if orderBasisFlag M s k = true then 1 else 0 := by
    cases orderBasisFlag M s k <;> simp only [hFactor, Bool.false_eq_true, ite_false, ite_true, natDegree_C, natDegree_X_add_C, le_refl]
  refine (Finset.sum_le_sum (fun k _ => H k)).trans ?_
  rw [← Finset.sum_filter]
  simp [orderA]

theorem classicalHPoly_low_rank {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (T : Fin (n+2) → ℝ) (hr : M.eRank.toNat < 2) : (classicalHPoly M T).coeff 2 = 0 := by
  rw [classicalHPoly,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s _
  apply coeff_eq_zero_of_natDegree_lt
  exact (hOrder_degree_le M T s).trans_lt (by rwa [orderA_card M hM s])

#print axioms classicalHPoly_low_rank
end KiwiLean.Speyer.Structure
