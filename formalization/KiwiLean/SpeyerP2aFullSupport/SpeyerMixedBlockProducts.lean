module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockOrders
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockAssembly

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {n : ℕ}

noncomputable def blockPositionsEquiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    (Σ k : levelsOf s x, Fin (fiberSpan s x k+1)) ≃ Fin (n+1) :=
  (Equiv.sigmaCongrRight (fiberOffsetEquiv s x hs)).trans (Equiv.sigmaFiberEquiv (levelAt s x))

theorem block_card_total (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    ∑ k : levelsOf s x, (fiberSpan s x k+1) = n+1 := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (blockPositionsEquiv s x hs)

noncomputable def blockQTerm (M : Matroid (Fin (n+1))) (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) (k : levelsOf s x) (p : FixedOrder (fiberSpan s x k+1)) : ℝ :=
  quotientProduct (orderBasisFlag (canonicalBlock M s x hs k) p) (localBlockLabels s s x hs z k ∘ p) /
    adjacentDenom (List.ofFn (localBlockLabels s s x hs z k ∘ p))

noncomputable def blockBTerm (M : Matroid (Fin (n+1))) (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) (k : levelsOf s x) (p : FixedOrder (fiberSpan s x k+1)) : ℝ[X] :=
  C ((adjacentDenom (List.ofFn (localBlockLabels s s x hs z k ∘ p)))⁻¹) *
    basisFactor (orderBasisFlag (canonicalBlock M s x hs k) p) (localBlockLabels s s x hs z k ∘ p)

theorem quotient_product_refine (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    quotientProduct (orderBasisFlag M t) (z ∘ t) =
       ∏ k : levelsOf s x, quotientProduct (orderBasisFlag (canonicalBlock M s x hs k)
         (refining_block_equiv s x hs ⟨t,ht⟩ k))
           (localBlockLabels s t x hs z k) := by
  unfold quotientProduct
  rw [←(blockPositionsEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  change (if orderBasisFlag M t (fiberOffsetEquiv s x hs k i).val then 1
      else localBlockLabels s t x hs z k i) = _
  rw [canonicalBlock_orderFlag M hM s t x hs ht k i]

theorem basis_product_refine (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    basisFactor (orderBasisFlag M t) (z ∘ t) =
       ∏ k : levelsOf s x, basisFactor (orderBasisFlag (canonicalBlock M s x hs k)
         (refining_block_equiv s x hs ⟨t,ht⟩ k))
           (localBlockLabels s t x hs z k) := by
  unfold basisFactor
  rw [←(blockPositionsEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  change (if orderBasisFlag M t (fiberOffsetEquiv s x hs k i).val then 1+C (-localBlockLabels s t x hs z k i)*X
      else 1) = _
  rw [canonicalBlock_orderFlag M hM s t x hs ht k i]

theorem quotient_refine_term (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    quotientProduct (orderBasisFlag M t) (z ∘ t) / tiedDen t x z =
    ∏ k, blockQTerm M s x hs z k (refining_block_equiv s x hs ⟨t,ht⟩ k) := by
  rw [quotient_product_refine M hM s t x hs ht z,tiedDen_factor_blocks s t x hs ht,
    ←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [localBlockLabels_refine s t x hs ht z k]
  rfl

theorem basis_refine_term (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    C ((tiedDen t x z)⁻¹) * basisFactor (orderBasisFlag M t) (z ∘ t) =
    ∏ k, blockBTerm M s x hs z k (refining_block_equiv s x hs ⟨t,ht⟩ k) := by
  rw [basis_product_refine M hM s t x hs ht z,tiedDen_factor_blocks s t x hs ht,
    ←Finset.prod_inv_distrib,map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [localBlockLabels_refine s t x hs ht z k]
  rfl

#print axioms basis_refine_term
end KiwiLean.Speyer.Structure.Cells
