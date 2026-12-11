module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockSigns
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotSumReindex

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {n : ℕ}

theorem quotient_flag_factorization (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) :
    (∑ t, if refinesPoint t x then quotientProduct (orderBasisFlag M t) (z ∘ t) / tiedDen t x z else 0) =
    ∏ k, localQWeight (canonicalBlock M s x hs k) (localBlockLabels s s x hs z k) := by
  change _ = ∏ k, ∑ p, blockQTerm M s x hs z k p
  rw [Fintype.prod_sum]
  exact sum_filter_equiv (fun t => refinesPoint t x) (refining_block_equiv s x hs) _ _
    (fun t => quotient_refine_term M hM s t.val x hs t.property z)

theorem basis_flag_poly_factorization (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) :
    (∑ t, if refinesPoint t x then C ((tiedDen t x z)⁻¹) * basisFactor (orderBasisFlag M t) (z ∘ t) else 0) =
    ∏ k, localBWeight (canonicalBlock M s x hs k) (localBlockLabels s s x hs z k) := by
  change _ = ∏ k, ∑ p, blockBTerm M s x hs z k p
  rw [Fintype.prod_sum]
  exact sum_filter_equiv (fun t => refinesPoint t x) (refining_block_equiv s x hs) _ _
    (fun t => basis_refine_term M hM s t.val x hs t.property z)

theorem basis_flag_coeff_factorization (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) (d : ℕ) :
    (∑ t, if refinesPoint t x then (basisFactor (orderBasisFlag M t) (z ∘ t)).coeff d / tiedDen t x z else 0) =
    (∏ k, localBWeight (canonicalBlock M s x hs k) (localBlockLabels s s x hs z k)).coeff d := by
  rw [←basis_flag_poly_factorization M hM s x hs z,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp [*,coeff_C_mul,div_eq_mul_inv,mul_comm]

#print axioms basis_flag_coeff_factorization
end KiwiLean.Speyer.Structure.Cells
