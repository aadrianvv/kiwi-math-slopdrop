module

public import KiwiLean.SpeyerP2bcSupport.P2cMixedCutFactor
public import KiwiLean.SpeyerP2bcSupport.P2bCutCrowdTransport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

noncomputable def cutMixedWeight {n : ℕ} (D K : Matroid (Fin (n+2))) (F : Set (Fin (n+2)))
    (z : Fin (n+2)→ℝ) (j : ℕ) : ℝ :=
  ∑ t, if refinesPoint t (centeredCutPoint F) then quotientProduct (orderBasisFlag K t) (z ∘ t) *
    (basisFactor (orderBasisFlag D t) (z ∘ t)).coeff j / tiedDen t (centeredCutPoint F) z else 0

theorem cutMixedWeight_sign {n : ℕ} (D K : Matroid (Fin (n+2))) (hgD : D.E=univ) (hgK : K.E=univ)
    (hnK : ∀ i,K.IsNonloop i) (hr : 2≤K.eRank.toNat) (F : Set (Fin (n+2)))
    (hne : F.Nonempty) (hp : F≠univ) (z : Fin (n+2)→ℝ) (hz : Function.Injective z) :
    let j := K.eRank.toNat-2
    0 ≤ cutMixedWeight D K F z j ∧ (¬K.IsFlat F → cutMixedWeight D K F z j = 0) := by
  intro j
  obtain ⟨s,hs⟩ := exists_order_refines_centeredCut F
  let x := centeredCutPoint F
  let a := levelAt s x 0
  let b := levelAt s x (Fin.last (n+1))
  let L := canonicalBlock K s x hs a
  let R := canonicalBlock K s x hs b
  let L' := canonicalBlock D s x hs a
  let R' := canonicalBlock D s x hs b
  let za := localBlockLabels s s x hs z a
  let zb := localBlockLabels s s x hs z b
  let P := localMixedPoly L' L za
  let Q := localMixedPoly R' R zb
  have E : cutMixedWeight D K F z j = (P*Q).coeff j := by
    rw [cutMixedWeight,mixed_refinement_coeff_factorization D K hgD hgK s x hs z j,
      prod_levels_centeredCut F hne hp s hs]
  have hL : 1≤L.eRank.toNat := centeredCut_first_chart_positive_rank K hnK F hne s hs
  have hsum : L.eRank.toNat+R.eRank.toNat=K.eRank.toNat := by
    have H := block_ranks_total K hgK s x hs
    rw [sum_levels_centeredCut F hne hp s hs] at H
    exact H
  have hza := hz.comp (blockEnumeration_injective s s x hs a)
  have hzb := hz.comp (blockEnumeration_injective s s x hs b)
  have pz (i : ℕ) (hi : i < L.eRank.toNat-1) : P.coeff i=0 := by
    rw [localMixedPoly_coeff]
    exact mixed_flag_zero_below_rank L' L (canonicalBlock_ground D s x hs a)
      (canonicalBlock_ground K s x hs a) i (by omega) za hza
  have qz (i : ℕ) (hi : i < R.eRank.toNat-1) : Q.coeff i=0 := by
    rw [localMixedPoly_coeff]
    exact mixed_flag_zero_below_rank R' R (canonicalBlock_ground D s x hs b)
      (canonicalBlock_ground K s x hs b) i (by omega) zb hzb
  rw [E]
  by_cases hR : R.eRank.toNat=0
  · have Z : (P*Q).coeff j = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro k hk
      have K₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
      have J : j = K.eRank.toNat-2 := rfl
      rw [pz _ (by omega),zero_mul]
    simp [Z]
  have J : j=(L.eRank.toNat-1)+(R.eRank.toNat-1) := by dsimp [j]; omega
  rw [J,coeff_mul_eq_first_supported P Q _ _ pz qz]
  refine ⟨mul_nonneg ?_ ?_,?_⟩
  · rw [localMixedPoly_coeff]
    exact mixed_flag_nonnegative_at_rank L' L (canonicalBlock_ground D s x hs a)
      (canonicalBlock_ground K s x hs a) (L.eRank.toNat-1) (by omega) za hza
  · rw [localMixedPoly_coeff]
    exact mixed_flag_nonnegative_at_rank R' R (canonicalBlock_ground D s x hs b)
      (canonicalBlock_ground K s x hs b) (R.eRank.toNat-1) (by omega) zb hzb
  · intro hn
    obtain ⟨e,he,hF⟩ : ∃ e, e∈K.closure F ∧ e∉F := by
      by_contra! h
      apply hn
      exact isFlat_iff_closure_eq.mpr (subset_antisymm h (K.subset_closure F (by rw [hgK]; exact subset_univ _)))
    let f := blockEnumeration s s x hs b
    have H := blockEnumeration_range K s s x hs hs b
    change range f=(blockMatroid K x (x.val (s (Fin.last (n+1))))).E at H
    rw [blockMatroid_last_cut K hgK F hp s hs] at H
    have hu : e∈(K ／ F).E := by simp [contract_ground,hgK,hF]
    obtain ⟨i,hi⟩ := (show e∈range f from H ▸ hu)
    have hloop : R.IsLoop i := by
      have ne : ¬R.IsNonloop i := by
        change ¬((blockMatroid K x (x.val (s (Fin.last (n+1))))).comap f).IsNonloop i
        rw [blockMatroid_last_cut K hgK F hp s hs,chart_nonloop,hi]
        exact (contract_isLoop_iff_mem_closure.mpr ⟨he,hF⟩).not_isNonloop
      exact R.isLoop_of_not_isNonloop (canonicalBlock_ground K s x hs b ▸ mem_univ i) ne
    have zero : Q.coeff (R.eRank.toNat-1) = 0 := by
      rw [localMixedPoly_coeff]
      exact mixed_flag_zero_at_rank_of_loop R' R (canonicalBlock_ground D s x hs b)
        (canonicalBlock_ground K s x hs b) (R.eRank.toNat-1) (by omega) hloop zb hzb
    rw [zero,mul_zero]

#print axioms cutMixedWeight_sign
end KiwiLean.Speyer.Structure.Cells
