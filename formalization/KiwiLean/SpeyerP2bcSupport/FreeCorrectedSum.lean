module

public import KiwiLean.SpeyerP2bcSupport.FreeTailGaps

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem addFreePoint_rank_eq {n : ℕ} (M : Matroid (Fin n)) (hM : M.E=Set.univ) :
    (addFreePoint M).eRank = M.eRank := by
  rw [eRank_def,addFreePoint_ground M hM,addFreePoint_eRk M hM]
  simp only [Set.preimage_univ,Set.mem_univ,ite_true]
  rw [← hM,eRk_ground,ENat.natCast_toNat (by rw [←eRk_ground]; exact finite_eRk _ _)]
  exact min_eq_left le_self_add

theorem localQuotientPoly_free_eq_sum_corrected {m : ℕ} (M : Matroid (Fin (m+1))) (hM : M.E=Set.univ)
    (b : FinOrder (m+1) → Fin (m+1)) (hb : ∀ s, orderBasisFlag M s (b s) = true)
    (H : ∀ s k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ (b s).val)
    (z : Fin (m+2) → ℝ) (hz : Function.Injective z) :
    localQuotientPoly (addFreePoint M) z true =
      ∑ s : FinOrder (m+1), C ((adjacentDenom (List.ofFn (fun j => z (s j).castSucc)))⁻¹) *
        freeCorrectedQuotient M s (b s) z := by
  unfold localQuotientPoly
  simp only [Bool.true_and]
  rw [← Equiv.sum_comp freeOrderEquiv _, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  exact insertion_free_order_sum M hM s (b s) (hb s) (H s) z hz

theorem localQuotientPoly_unfiltered_eq_sum {n : ℕ} (M : Matroid (Fin (n+1))) (z : Fin (n+1) → ℝ) :
    localQuotientPoly M z false =
      ∑ s : FinOrder (n+1), C ((adjacentDenom (List.ofFn (z ∘ s)))⁻¹) *
        unfilteredQuotientNumerator M s z := by
  simp [localQuotientPoly,unfilteredQuotientNumerator]

theorem localQuotientPoly_free_difference {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=Set.univ)
    (b : FinOrder (n+1) → Fin (n+1)) (hb : ∀ s, orderBasisFlag M s (b s) = true)
    (H : ∀ s k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ (b s).val)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    let a (i : Fin (n+1)) := z i.castSucc
    localQuotientPoly (addFreePoint M) z true - localQuotientPoly M a false =
      (∑ s : FinOrder (n+1), C ((adjacentDenom (List.ofFn (a ∘ s)))⁻¹) *
        (C (a (s (Fin.last n))-a (s (b s))) * filteredQuotientNumerator M s a))*X := by
  dsimp only
  rw [localQuotientPoly_free_eq_sum_corrected M hM b hb H z hz,
    localQuotientPoly_unfiltered_eq_sum,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Function.comp_def]
  rw [←mul_sub,free_corrected_minus_unfiltered M s (b s) (hb s) (H s) z]
  simp only [mul_assoc]

#print axioms localQuotientPoly_free_difference
end KiwiLean.Speyer.Structure.Cells
