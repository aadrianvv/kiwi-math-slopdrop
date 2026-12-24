module

public import KiwiLean.SpeyerP2bcSupport.P2cMixedAtRank
public import KiwiLean.SpeyerP2bcSupport.P2bCutBasics

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

noncomputable def localMixedPoly {n : ℕ} (D K : Matroid (Fin (n+1))) (z : Fin (n+1)→ℝ) : ℝ[X] :=
  ∑ p : FixedOrder (n+1),
    C (quotientProduct (orderBasisFlag K p) (z ∘ p) / adjacentDenom (List.ofFn (z ∘ p))) *
      basisFactor (orderBasisFlag D p) (z ∘ p)

theorem localMixedPoly_coeff {n : ℕ} (D K : Matroid (Fin (n+1))) (z : Fin (n+1)→ℝ) (j : ℕ) :
    (localMixedPoly D K z).coeff j =
      ∑ p : FixedOrder (n+1), quotientProduct (orderBasisFlag K p) (z ∘ p) *
        (basisFactor (orderBasisFlag D p) (z ∘ p)).coeff j / adjacentDenom (List.ofFn (z ∘ p)) := by
  rw [localMixedPoly,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_C_mul]
  ring

noncomputable def blockMixedTerm {n : ℕ} (D K : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ)
    (k : levelsOf s x) (p : FixedOrder (fiberSpan s x k+1)) : ℝ[X] :=
  let v := localBlockLabels s s x hs z k ∘ p
  C (quotientProduct (orderBasisFlag (canonicalBlock K s x hs k) p) v / adjacentDenom (List.ofFn v)) *
    basisFactor (orderBasisFlag (canonicalBlock D s x hs k) p) v

theorem mixed_refinement_product {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1)→ℝ) :
    C (quotientProduct (orderBasisFlag K t) (z ∘ t) / tiedDen t x z) *
        basisFactor (orderBasisFlag D t) (z ∘ t) =
      ∏ k, blockMixedTerm D K s x hs z k (refining_block_equiv s x hs ⟨t,ht⟩ k) := by
  rw [quotient_product_refine K hK s t x hs ht z,basis_product_refine D hD s t x hs ht z,
    tiedDen_factor_blocks s t x hs ht,←Finset.prod_div_distrib,map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [localBlockLabels_refine s t x hs ht z k]
  rfl

theorem mixed_refinement_coeff_factorization {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (z : Fin (n+1)→ℝ) (j : ℕ) :
    (∑ t, if refinesPoint t x then quotientProduct (orderBasisFlag K t) (z ∘ t) *
      (basisFactor (orderBasisFlag D t) (z ∘ t)).coeff j / tiedDen t x z else 0) =
      (∏ k,localMixedPoly (canonicalBlock D s x hs k) (canonicalBlock K s x hs k)
        (localBlockLabels s s x hs z k)).coeff j := by
  have H : (∑ t, if refinesPoint t x then C (quotientProduct (orderBasisFlag K t) (z ∘ t) / tiedDen t x z) *
      basisFactor (orderBasisFlag D t) (z ∘ t) else 0) =
      ∏ k,localMixedPoly (canonicalBlock D s x hs k) (canonicalBlock K s x hs k)
        (localBlockLabels s s x hs z k) := by
    change _ = ∏ k, ∑ p, blockMixedTerm D K s x hs z k p
    rw [Fintype.prod_sum]
    exact sum_filter_equiv (fun t => refinesPoint t x) (refining_block_equiv s x hs) _ _
      (fun t => mixed_refinement_product D K hD hK s t.val x hs t.property z)
  rw [←H,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : refinesPoint p x
  · rw [ite_eq_left hp,ite_eq_left hp,coeff_C_mul]
    ring
  · simp [hp]

#print axioms mixed_refinement_coeff_factorization
end KiwiLean.Speyer.Structure.Cells
