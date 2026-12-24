module

public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

set_option maxHeartbeats 1500000 in
theorem mixed_flag_nonnegative_at_rank {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (j : ℕ) (hj : j+1=K.eRank.toNat) (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    0 ≤ ∑ s : FixedOrder (n+1),
      quotientProduct (orderBasisFlag K s) (z ∘ s) *
        (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j /
      adjacentDenom (List.ofFn (z ∘ s)) := by
  let F (s : FinOrder (n+1)) := quotientProduct (orderBasisFlag K s) (z ∘ s)
  let G (s : FinOrder (n+1)) := (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j
  have E : (∑ s : FixedOrder (n+1), F s * G s / adjacentDenom (List.ofFn (z ∘ s))) =
      ∑ s, F s * G s * (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹ := by
    simp only [adjacentDenom_ofFn,Function.comp_apply,div_eq_mul_inv]
  change 0 ≤ ∑ s, F s * G s / adjacentDenom (List.ofFn (z ∘ s))
  rw [E]
  obtain ⟨d,tr,H⟩ := mixed_flag_regroup z hz F G
  rw [H]
  apply Finset.sum_nonneg
  intro x hx
  obtain ⟨⟨s,t⟩,_,Hst⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_,hs,ht⟩ := (mem_pointsPair_iff s t d x).mp Hst
  have P := (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mp Hst
  change 0 ≤ (∑ u, if refinesPoint u x then quotientProduct (orderBasisFlag K u) (z ∘ u)/tiedDen u x z else 0) *
    (∑ v, if refinesPoint v (x-d) then
      (basisFactor (orderBasisFlag D v) (z ∘ v)).coeff j/tiedDen v (x-d) z else 0)
  rw [quotient_flag_factorization K hK s x hs z,basis_flag_coeff_factorization D hD t (x-d) ht z]
  let a (k : levelsOf s x) := fiberSpan s x k+1-(canonicalBlock K s x hs k).eRank.toNat
  have hdeg : (∑ k, a k) + j =
      (∑ k : levelsOf s x, fiberSpan s x k) + ∑ k : levelsOf t (x-d), fiberSpan t (x-d) k := by
    have H₁ := block_nullities_total K hK s x hs
    have H₂ := two_fiber_spans_total s t x d hs ht P (tr s t x)
    change (∑ k, a k)=n+1-K.eRank.toNat at H₁
    have H₃ := eRank_nat_le_size K hK
    omega
  exact scalar_times_trailing_nonnegative
    (fun k => localQWeight (canonicalBlock K s x hs k) (localBlockLabels s s x hs z k))
    (fun k => localBWeight (canonicalBlock D t (x-d) ht k) (localBlockLabels t t (x-d) ht z k))
    a (fiberSpan s x) (fiberSpan t (x-d)) _ hdeg
    (fun k => (localQWeight_support_sign _ (canonicalBlock_ground K s x hs k) _
      (hz.comp (blockEnumeration_injective s s x hs k))).1)
    (fun k => (localQWeight_support_sign _ (canonicalBlock_ground K s x hs k) _
      (hz.comp (blockEnumeration_injective s s x hs k))).2)
    (fun k => localBWeight_trailing _ (canonicalBlock_ground D t (x-d) ht k) _
      (hz.comp (blockEnumeration_injective t t (x-d) ht k)))

set_option maxHeartbeats 1500000 in
theorem mixed_flag_zero_below_rank {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (j : ℕ) (hj : j+1<K.eRank.toNat) (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    (∑ s : FixedOrder (n+1),
      quotientProduct (orderBasisFlag K s) (z ∘ s) *
        (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j /
      adjacentDenom (List.ofFn (z ∘ s))) = 0 := by
  let F (s : FinOrder (n+1)) := quotientProduct (orderBasisFlag K s) (z ∘ s)
  let G (s : FinOrder (n+1)) := (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j
  have E : (∑ s : FixedOrder (n+1), F s * G s / adjacentDenom (List.ofFn (z ∘ s))) =
      ∑ s, F s * G s * (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹ := by
    simp only [adjacentDenom_ofFn,Function.comp_apply,div_eq_mul_inv]
  change (∑ s, F s * G s / adjacentDenom (List.ofFn (z ∘ s))) = 0
  rw [E]
  obtain ⟨d,tr,H⟩ := mixed_flag_regroup z hz F G
  rw [H]

  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨⟨s,t⟩,_,Hst⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_,hs,ht⟩ := (mem_pointsPair_iff s t d x).mp Hst
  have P := (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mp Hst
  change (∑ u, if refinesPoint u x then quotientProduct (orderBasisFlag K u) (z ∘ u)/tiedDen u x z else 0) *
    (∑ v, if refinesPoint v (x-d) then
      (basisFactor (orderBasisFlag D v) (z ∘ v)).coeff j/tiedDen v (x-d) z else 0) = 0
  rw [quotient_flag_factorization K hK s x hs z,basis_flag_coeff_factorization D hD t (x-d) ht z]
  let a (q : levelsOf s x) := fiberSpan s x q+1-(canonicalBlock K s x hs q).eRank.toNat
  let L (q : levelsOf s x) := localQWeight (canonicalBlock K s x hs q) (localBlockLabels s s x hs z q)
  let R (q : levelsOf t (x-d)) := localBWeight (canonicalBlock D t (x-d) ht q)
    (localBlockLabels t t (x-d) ht z q)
  change (∏ q,L q)*(∏ q,R q).coeff j = 0
  by_contra hn
  obtain ⟨hL,hR⟩ := mul_ne_zero_iff.mp hn
  have leQ : (∑ q : levelsOf s x, fiberSpan s x q) ≤ ∑ q, a q := by
    apply Finset.sum_le_sum
    intro q _
    apply (localQWeight_support_sign _ (canonicalBlock_ground K s x hs q) _
      (hz.comp (blockEnumeration_injective s s x hs q))).1
    exact (Finset.prod_ne_zero_iff.mp hL) q (Finset.mem_univ _)
  have he (q : levelsOf t (x-d)) := localBWeight_trailing _ (canonicalBlock_ground D t (x-d) ht q) _
    (hz.comp (blockEnumeration_injective t t (x-d) ht q))
  choose Q _ hQ using he
  have hQ' (q : levelsOf t (x-d)) : R q = X^(fiberSpan t (x-d) q)*Q q := hQ q
  have H : (∏ q,R q) = X^(∑ q : levelsOf t (x-d), fiberSpan t (x-d) q)*(∏ q,Q q) := by
    simp only [hQ',Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have ltD : j < ∑ q : levelsOf t (x-d), fiberSpan t (x-d) q := by
    have H₁ := block_nullities_total K hK s x hs
    have H₂ := two_fiber_spans_total s t x d hs ht P (tr s t x)
    change (∑ q, a q) = n+1-K.eRank.toNat at H₁
    have H₃ := eRank_nat_le_size K hK
    omega
  rw [H,mul_comm (X^_) _,coeff_mul_X_pow',ite_eq_right (not_le_of_gt ltD)] at hR
  exact hR rfl


theorem localQWeight_zero_of_rankOne_loop {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (z : Fin (n+1)→ℝ) (hz : Function.Injective z) (hr : M.eRank.toNat=1)
    (e : Fin (n+1)) (he : ¬M.IsNonloop e) : localQWeight M z=0 := by
  cases n with
  | zero =>
    have H : M.E={e} := by
      rw [hg]
      ext i
      have hh : i=e := Fin.ext (by have := i.isLt; have := e.isLt; omega)
      simp [hh]
    have L := M.isLoop_of_not_isNonloop (hg ▸ mem_univ e) he
    have H' : M.eRank=0 := by rw [←eRk_ground,H,L.eRk_eq]
    simp [H'] at hr
  | succ n =>
    rw [localQWeight_def,localQBy_full M id Function.injective_id (by simp [hg]) z hz]
    exact ite_eq_right (fun h => he (h.2 e))

set_option maxHeartbeats 1500000 in
theorem mixed_flag_zero_at_rank_of_loop {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (j : ℕ) (hj : j+1=K.eRank.toNat) {e : Fin (n+1)} (he : K.IsLoop e) (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    (∑ s : FixedOrder (n+1),
      quotientProduct (orderBasisFlag K s) (z ∘ s) *
        (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j /
      adjacentDenom (List.ofFn (z ∘ s))) = 0 := by
  let F (s : FinOrder (n+1)) := quotientProduct (orderBasisFlag K s) (z ∘ s)
  let G (s : FinOrder (n+1)) := (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j
  have E : (∑ s : FixedOrder (n+1), F s * G s / adjacentDenom (List.ofFn (z ∘ s))) =
      ∑ s, F s * G s * (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹ := by
    simp only [adjacentDenom_ofFn,Function.comp_apply,div_eq_mul_inv]
  change (∑ s, F s * G s / adjacentDenom (List.ofFn (z ∘ s))) = 0
  rw [E]
  obtain ⟨d,tr,H⟩ := mixed_flag_regroup z hz F G
  rw [H]

  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨⟨s,t⟩,_,Hst⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_,hs,ht⟩ := (mem_pointsPair_iff s t d x).mp Hst
  have P := (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mp Hst
  change (∑ u, if refinesPoint u x then quotientProduct (orderBasisFlag K u) (z ∘ u)/tiedDen u x z else 0) *
    (∑ v, if refinesPoint v (x-d) then
      (basisFactor (orderBasisFlag D v) (z ∘ v)).coeff j/tiedDen v (x-d) z else 0) = 0
  rw [quotient_flag_factorization K hK s x hs z,basis_flag_coeff_factorization D hD t (x-d) ht z]
  let a (q : levelsOf s x) := fiberSpan s x q+1-(canonicalBlock K s x hs q).eRank.toNat
  let L (q : levelsOf s x) := localQWeight (canonicalBlock K s x hs q) (localBlockLabels s s x hs z q)
  let R (q : levelsOf t (x-d)) := localBWeight (canonicalBlock D t (x-d) ht q)
    (localBlockLabels t t (x-d) ht z q)
  change (∏ q,L q)*(∏ q,R q).coeff j = 0
  by_contra hn
  obtain ⟨hL,hR⟩ := mul_ne_zero_iff.mp hn
  have leQ : (∑ q : levelsOf s x, fiberSpan s x q) ≤ ∑ q, a q := by
    apply Finset.sum_le_sum
    intro q _
    apply (localQWeight_support_sign _ (canonicalBlock_ground K s x hs q) _
      (hz.comp (blockEnumeration_injective s s x hs q))).1
    exact (Finset.prod_ne_zero_iff.mp hL) q (Finset.mem_univ _)
  have he (q : levelsOf t (x-d)) := localBWeight_trailing _ (canonicalBlock_ground D t (x-d) ht q) _
    (hz.comp (blockEnumeration_injective t t (x-d) ht q))
  choose Q _ hQ using he
  have hQ' (q : levelsOf t (x-d)) : R q = X^(fiberSpan t (x-d) q)*Q q := hQ q
  have H : (∏ q,R q) = X^(∑ q : levelsOf t (x-d), fiberSpan t (x-d) q)*(∏ q,Q q) := by
    simp only [hQ',Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

  let a₀ := levelAt s x (s.symm e)
  have hequal : a a₀ = fiberSpan s x a₀ := by
    have le (q : levelsOf s x) : fiberSpan s x q ≤ a q := by
      exact (localQWeight_support_sign _ (canonicalBlock_ground K s x hs q) _
        (hz.comp (blockEnumeration_injective s s x hs q))).1
        (Finset.prod_ne_zero_iff.mp hL q (Finset.mem_univ _))
    apply le_antisymm _ (le a₀)
    by_contra! h
    have ds := Finset.sum_lt_sum (s:=Finset.univ) (fun q _ => le q)
      ⟨a₀,Finset.mem_univ _,h⟩
    have H₁ := block_nullities_total K hK s x hs
    have H₂ := two_fiber_spans_total s t x d hs ht P (tr s t x)
    change (∑ q, a q) = n+1-K.eRank.toNat at H₁
    have H₃ := eRank_nat_le_size K hK
    have ltD : j < ∑ q : levelsOf t (x-d), fiberSpan t (x-d) q := by omega
    rw [H,mul_comm (X^_) _,coeff_mul_X_pow',ite_eq_right (not_le_of_gt ltD)] at hR
    exact hR rfl
  let f := blockEnumeration s s x hs a₀
  let C := canonicalBlock K s x hs a₀
  have hc := canonicalBlock_ground K s x hs a₀
  have hc₁ : C.eRank.toNat=1 := by
    have H := eRank_nat_le_size C hc
    change fiberSpan s x a₀+1-C.eRank.toNat = _ at hequal
    omega
  have HR := blockEnumeration_range K s s x hs hs a₀
  have ee : e ∈ (blockMatroid K x a₀.val).E := by
    rw [blockMatroid,restrict_ground_eq]
    change x.val e = x.val (s (s.symm e))
    rw [s.apply_symm_apply]
  obtain ⟨i,hi⟩ := (show e∈range f from HR ▸ ee)
  have hl : ¬C.IsNonloop i := by
    change ¬((blockMatroid K x a₀.val).comap f).IsNonloop i
    rw [chart_nonloop,hi,blockMatroid,restrict_isNonloop_iff]
    intro c
    have E₀ : e ∉ {j | a₀.val < x.val j} := by
      change ¬x.val (s (s.symm e)) < x.val e
      rw [s.apply_symm_apply]
      exact lt_irrefl _
    exact (contract_isLoop_iff_mem_closure.mpr ⟨he.mem_closure _,E₀⟩).not_isNonloop c.1
  have hq : L a₀ = 0 := localQWeight_zero_of_rankOne_loop C hc _ (hz.comp
    (blockEnumeration_injective s s x hs a₀)) hc₁ i hl
  exact (Finset.prod_ne_zero_iff.mp hL) a₀ (Finset.mem_univ _) hq

#print axioms mixed_flag_zero_at_rank_of_loop
#print axioms mixed_flag_zero_below_rank
#print axioms mixed_flag_nonnegative_at_rank
end KiwiLean.Speyer.Structure.Cells
