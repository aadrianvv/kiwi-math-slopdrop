module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockFactorization
public import KiwiLean.SpeyerP2bcSupport.P2bQuotientBlockFull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped Classical BigOperators
variable {n : ℕ}

noncomputable def tiedRatioDenom (t : FinOrder (n+1)) (x : RealZeroSum n) (z : Fin (n+1) → ℝ) : ℝ :=
  ∏ i : (tiedIndices (orderRow t) x), (1-z (t i.val.succ)/z (t i.val.castSucc))

theorem tiedRatioDenom_factor (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    tiedRatioDenom t x z = ∏ k : levelsOf s x, ratioPathDenom (List.ofFn (localBlockLabels s t x hs z k)) := by
  unfold tiedRatioDenom
  rw [tiedIndices_refine_eq s t x hs ht,←(fiberEdgesEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  rw [ratioPathDenom_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  have E := fiberEdge_endpoints s x hs k i
  change 1-z (t (fiberEdge s x k i).succ)/z (t (fiberEdge s x k i).castSucc) =
    1-z (t (fiberOffsetEquiv s x hs k i.succ).val)/z (t (fiberOffsetEquiv s x hs k i.castSucc).val)
  rw [E.1,E.2]

theorem quotient_product_refine_multiplicative (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x)
    (z : Fin (n+1) → ℝ) (v : ℝ) :
    localQuotientProduct (orderBasisFlag M t) (z ∘ t) v =
       ∏ k : levelsOf s x, localQuotientProduct (orderBasisFlag (canonicalBlock M s x hs k)
         (refining_block_equiv s x hs ⟨t,ht⟩ k))
           (localBlockLabels s t x hs z k) v := by
  unfold localQuotientProduct
  rw [←(blockPositionsEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  change (if orderBasisFlag M t (fiberOffsetEquiv s x hs k i).val then 1
      else 1+v*localBlockLabels s t x hs z k i) = _
  rw [canonicalBlock_orderFlag M hM s t x hs ht k i]

theorem quotient_refine_term_multiplicative (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x)
    (z : Fin (n+1) → ℝ) (v : ℝ) :
    localQuotientProduct (orderBasisFlag M t) (z ∘ t) v / tiedRatioDenom t x z =
    ∏ k : levelsOf s x, localQuotientOrder (canonicalBlock M s x hs k)
      (List.ofFn (refining_block_equiv s x hs ⟨t,ht⟩ k))
      (localBlockLabels s s x hs z k ∘ refining_block_equiv s x hs ⟨t,ht⟩ k) v := by
  rw [quotient_product_refine_multiplicative M hM s t x hs ht z v,
    tiedRatioDenom_factor s t x hs ht,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [localBlockLabels_refine s t x hs ht z k]
  unfold localQuotientOrder
  have E := funext (orderFlag_eq_rankJump (canonicalBlock M s x hs k)
    (refining_block_equiv s x hs ⟨t,ht⟩ k))
  rw [E]

set_option maxHeartbeats 1500000 in
theorem multiplicative_quotient_flag_loop_products
    (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) (hn : ∀ i, z i≠0) (v : ℝ) :
    (∑ t, if refinesPoint t x then
      localQuotientProduct (orderBasisFlag M t) (z ∘ t) v / tiedRatioDenom t x z else 0) =
    ∏ k : levelsOf s x, ∏ i : Fin (fiberSpan s x k+1),
      if (canonicalBlock M s x hs k).IsLoop i then 1+v*localBlockLabels s s x hs z k i else 1 := by
  have H (k : levelsOf s x) :
      localQuotientSum (canonicalBlock M s x hs k) id (localBlockLabels s s x hs z k) v =
        ∏ i : Fin (fiberSpan s x k+1), if (canonicalBlock M s x hs k).IsLoop i
          then 1+v*localBlockLabels s s x hs z k i else 1 := by
    exact localQuotientSum_eq_loop_product _ (canonicalBlock M s x hs k)
      id Function.injective_id (by rw [canonicalBlock_ground]; exact Set.range_id)
      (localBlockLabels s s x hs z k) (hz.comp (blockEnumeration_injective s s x hs k))
      (fun i=>hn _) v
  calc
    _ = ∏ k, localQuotientSum (canonicalBlock M s x hs k) id (localBlockLabels s s x hs z k) v := by
      have E (k : levelsOf s x) :
          localQuotientSum (canonicalBlock M s x hs k) id (localBlockLabels s s x hs z k) v =
          ∑ p : FixedOrder (fiberSpan s x k+1), localQuotientOrder (canonicalBlock M s x hs k) (List.ofFn p)
            (localBlockLabels s s x hs z k ∘ p) v := rfl
      simp only [E]
      rw [Fintype.prod_sum]
      exact sum_filter_equiv (fun t => refinesPoint t x) (refining_block_equiv s x hs) _ _
        (fun t => quotient_refine_term_multiplicative M hM s t.val x hs t.property z v)
    _ = _ := Finset.prod_congr rfl (fun k _=>H k)

def orderPointLabel (M : Matroid (Fin (n+1))) (x : RealZeroSum n) (i : Fin (n+1)) : Prop :=
  i ∈ M.E ∧ i ∉ M.closure {j | j∈M.E ∧ x.val i < x.val j}

theorem canonicalBlock_isLoop_iff_missing_label
    (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (k : levelsOf s x)
    (i : Fin (fiberSpan s x k+1)) :
    (canonicalBlock M s x hs k).IsLoop i ↔
      ¬orderPointLabel M x (blockEnumeration s s x hs k i) := by
  let e := blockEnumeration s s x hs k i
  have eh : x.val e = k.val := by
    exact congrArg Subtype.val (fiberOffsetEquiv s x hs k i).property
  have H := (chart_nonloop (blockMatroid M x k.val) (blockEnumeration s s x hs k) i)
  unfold canonicalBlock
  have hE : i ∈ ((blockMatroid M x k.val).comap (blockEnumeration s s x hs k)).E := by
    change i ∈ (canonicalBlock M s x hs k).E
    rw [canonicalBlock_ground]; exact mem_univ _
  rw [← not_isNonloop_iff hE,H]
  change ¬((M ／ {j | k.val < x.val j}) ↾ {j | x.val j=k.val}).IsNonloop e ↔
    ¬orderPointLabel M x e
  rw [restrict_isNonloop_iff,contract_isNonloop_iff]
  simp [orderPointLabel,hM,eh]

theorem multiplicative_quotient_flag_matches_labels
    (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) (hn : ∀ i, z i≠0) (v : ℝ) :
    (∑ t, if refinesPoint t x then
      localQuotientProduct (orderBasisFlag M t) (z ∘ t) v / tiedRatioDenom t x z else 0) =
    ∏ i : Fin (n+1), if orderPointLabel M x i then 1 else 1+v*z i := by
  rw [multiplicative_quotient_flag_loop_products M hM s x hs z hz hn v,
    ← (Equiv.prod_comp s _), ← (blockPositionsEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  rw [canonicalBlock_isLoop_iff_missing_label M hM s x hs k i]
  have E : s ((blockPositionsEquiv s x hs) ⟨k,i⟩) = blockEnumeration s s x hs k i := rfl
  have H : localBlockLabels s s x hs z k i = z (blockEnumeration s s x hs k i) := rfl
  rw [E,H]
  by_cases h : orderPointLabel M x (blockEnumeration s s x hs k i) <;> simp [h]

#print axioms multiplicative_quotient_flag_loop_products
#print axioms multiplicative_quotient_flag_matches_labels
end KiwiLean.Speyer.Structure.Cells
