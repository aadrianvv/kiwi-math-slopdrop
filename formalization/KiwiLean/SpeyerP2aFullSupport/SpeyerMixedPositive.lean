module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockFactorization
public import KiwiLean.SpeyerP2aFullSupport.SpeyerP2aAssembly

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {E : Type*}

set_option maxHeartbeats 1500000 in
theorem mixed_flag_nonnegative {n : ℕ} (D K : Matroid (Fin (n+1)))
    (hD : D.E=univ) (hK : K.E=univ) (hR : 2 ≤ D.eRank.toNat)
    (hRK : K.eRank.toNat+1=D.eRank.toNat) (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    0 ≤ ∑ s : FixedOrder (n+1),
      quotientProduct (orderBasisFlag K s) (z ∘ s) *
        (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff (D.eRank.toNat-2) /
      adjacentDenom (List.ofFn (z ∘ s)) := by
  let F (s : FinOrder (n+1)) := quotientProduct (orderBasisFlag K s) (z ∘ s)
  let G (s : FinOrder (n+1)) := (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff (D.eRank.toNat-2)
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
      (basisFactor (orderBasisFlag D v) (z ∘ v)).coeff (D.eRank.toNat-2)/tiedDen v (x-d) z else 0)
  rw [quotient_flag_factorization K hK s x hs z,basis_flag_coeff_factorization D hD t (x-d) ht z]
  let a (k : levelsOf s x) := fiberSpan s x k+1-(canonicalBlock K s x hs k).eRank.toNat
  have hdeg : (∑ k, a k) + (D.eRank.toNat-2) =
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

theorem fss_positive_rebuilt : FSSPositivePair E := by
  intro D K hd hk n f hf hD hK z hz
  let D₀ := D.comap f
  let K₀ := K.comap f
  have E₁ : D₀.eRank.toNat = matroidRankNat D := by rw [chart_rank D f hD]; rfl
  have E₂ : K₀.eRank.toNat = matroidRankNat K := by rw [chart_rank K f hK]; rfl
  have H := mixed_flag_nonnegative D₀ K₀ (chart_ground D f hD) (chart_ground K f hK)
    (E₁.symm ▸ hd) (by rw [E₂,E₁]; exact hk) z hz
  dsimp only [D₀,K₀] at H
  have C (M : Matroid E) (s : FixedOrder (n+1)) : orderBasisFlag (M.comap f) s =
      fun i => rankJump M (List.ofFn (f ∘ s)) i.val :=
    funext (chart_jump M f s)
  simp_rw [C] at H
  change (D.comap f).eRank.toNat = matroidRankNat D at E₁
  rw [E₁] at H
  exact H

#print axioms fss_positive_rebuilt
end KiwiLean.Speyer.Structure.Cells
