module

public import KiwiLean.SpeyerP2bcSupport.QuotientCollision
public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial
open scoped Classical BigOperators Polynomial

theorem fiberOffset_last_iff {n : ℕ} (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (k : levelsOf s x) (i : Fin (fiberSpan s x k+1)) :
    (fiberOffsetEquiv s x hs k i).val.val = n ↔
      k = levelAt s x (Fin.last n) ∧ i.val = fiberSpan s x k := by
  let j := fiberOffsetEquiv s x hs k i
  have H := (fiber_interval s x hs k j.val).mp j.property
  have Hb : (fiberLo s x k).val + i.val = j.val.val := rfl
  change j.val.val = n ↔ _
  constructor
  · intro hn
    have e : j.val = Fin.last n := Fin.ext hn
    refine ⟨e ▸ j.property.symm,?_⟩
    change (fiberLo s x k).val ≤ j.val.val ∧ j.val.val ≤ (fiberHi s x k).val at H
    have K := (fiberHi s x k).isLt
    unfold fiberSpan
    omega
  · rintro ⟨hk,hi⟩
    have hl := (fiber_interval s x hs k (Fin.last n)).mp hk.symm
    change _ ∧ n ≤ (fiberHi s x k).val at hl
    have Hle := fiber_lo_le_hi s x k
    change (fiberLo s x k).val ≤ (fiberHi s x k).val at Hle
    have K := (fiberHi s x k).isLt
    unfold fiberSpan at hi
    omega

noncomputable def localQuotientPoly {m : ℕ} (M : Matroid (Fin (m+1)))
    (z : Fin (m+1) → ℝ) (terminal : Bool) : ℝ[X] :=
  ∑ p : FinOrder (m+1), C ((adjacentDenom (List.ofFn (z ∘ p)))⁻¹) *
    ∏ j, poly_quotientFactor (z (p j)) (orderBasisFlag M p j) (terminal && decide (j.val=m))

noncomputable def quotientPolyWeight {m : ℕ} (b : Fin (m+1) → Bool)
    (z : Fin (m+1) → ℝ) : ℝ[X] :=
  ∏ j, poly_quotientFactor (z j) (b j) (decide (j.val=m))

noncomputable def blockQuotientPolyTerm {n : ℕ} (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ)
    (k : levelsOf s x) (p : FixedOrder (fiberSpan s x k+1)) : ℝ[X] :=
  let v := localBlockLabels s s x hs z k ∘ p
  C ((adjacentDenom (List.ofFn v))⁻¹) *
    ∏ j, poly_quotientFactor (v j) (orderBasisFlag (canonicalBlock M s x hs k) p j)
      (decide (k=levelAt s x (Fin.last n)) && decide (j.val=fiberSpan s x k))

theorem quotient_poly_product_refine {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=Set.univ)
    (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    quotientPolyWeight (orderBasisFlag M t) (z ∘ t) =
       ∏ k : levelsOf s x, ∏ j, poly_quotientFactor (localBlockLabels s t x hs z k j)
         (orderBasisFlag (canonicalBlock M s x hs k) (refining_block_equiv s x hs ⟨t,ht⟩ k) j)
         (decide (k=levelAt s x (Fin.last n)) && decide (j.val=fiberSpan s x k)) := by
  unfold quotientPolyWeight
  rw [←(blockPositionsEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro j _
  change poly_quotientFactor (localBlockLabels s t x hs z k j)
    (orderBasisFlag M t (fiberOffsetEquiv s x hs k j).val)
    (decide ((fiberOffsetEquiv s x hs k j).val.val = n)) = _
  rw [canonicalBlock_orderFlag M hM s t x hs ht k j]
  simp only [fiberOffset_last_iff s x hs k j]
  by_cases hk : k = levelAt s x (Fin.last n) <;> simp [hk]

theorem quotient_poly_refine_term {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=Set.univ)
    (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    C ((tiedDen t x z)⁻¹) * quotientPolyWeight (orderBasisFlag M t) (z ∘ t) =
      ∏ k, blockQuotientPolyTerm M s x hs z k (refining_block_equiv s x hs ⟨t,ht⟩ k) := by
  rw [quotient_poly_product_refine M hM s t x hs ht z,tiedDen_factor_blocks s t x hs ht,
    ←Finset.prod_inv_distrib,map_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [localBlockLabels_refine s t x hs ht z k]
  rfl

theorem quotient_flag_poly_factorization {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=Set.univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) :
    (∑ t, if refinesPoint t x then C ((tiedDen t x z)⁻¹) * quotientPolyWeight (orderBasisFlag M t) (z ∘ t) else 0) =
    ∏ k, ∑ p, blockQuotientPolyTerm M s x hs z k p := by
  rw [Fintype.prod_sum]
  exact sum_filter_equiv (fun t => refinesPoint t x) (refining_block_equiv s x hs) _ _
    (fun t => quotient_poly_refine_term M hM s t.val x hs t.property z)

#print axioms quotient_flag_poly_factorization
end KiwiLean.Speyer.Structure.Cells
