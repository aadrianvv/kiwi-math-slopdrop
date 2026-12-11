module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockProducts
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedActualCharts

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {n : ℕ}

theorem orderFlag_sum_rank {k : ℕ} (M : Matroid (Fin k)) (hM : M.E=univ) (s : FinOrder k) :
    (∑ i, (if orderBasisFlag M s i then 1 else 0 : ℕ)) = M.eRank.toNat := by
  let A := Finset.univ.filter (fun i => orderBasisFlag M s i)
  have H : ((A.map s.toEmbedding : Finset (Fin k)) : Set (Fin k)) = greedyPrefixSet M s k := by
    ext x
    obtain ⟨i,rfl⟩ := s.surjective x
    simp [A,greedyPrefixSet,atPos]
  have C := congrArg Set.encard H
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, (greedyFullBase M s hM).encard_eq_eRank] at C
  have K := congrArg ENat.toNat C
  simp only [ENat.toNat_natCast] at K
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact K

theorem block_ranks_total (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    ∑ k : levelsOf s x, (canonicalBlock M s x hs k).eRank.toNat = M.eRank.toNat := by
  simp_rw [←orderFlag_sum_rank _ (canonicalBlock_ground M s x hs _) (refining_block_equiv s x hs ⟨s,hs⟩ _),
    canonicalBlock_orderFlag M hM s s x hs hs]
  rw [←orderFlag_sum_rank M hM s,←(blockPositionsEquiv s x hs).sum_comp,Fintype.sum_sigma]
  rfl

theorem eRank_nat_le_size {k : ℕ} (M : Matroid (Fin k)) (hM : M.E=univ) :
    M.eRank.toNat ≤ k := by
  rw [eRank_def,hM]
  have H := M.eRk_le_encard M.E
  rw [hM,encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at H
  exact ENat.toNat_le_toNat H (by simp)

theorem block_nullities_total (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    (∑ k : levelsOf s x, (fiberSpan s x k+1-(canonicalBlock M s x hs k).eRank.toNat)) =
      n+1-M.eRank.toNat := by
  have H (k) : (canonicalBlock M s x hs k).eRank.toNat ≤ fiberSpan s x k+1 :=
    eRank_nat_le_size _ (canonicalBlock_ground M s x hs k)
  rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => H i),block_ranks_total M hM s x hs,block_card_total s x hs]

theorem two_fiber_spans_total (s t : FinOrder (n+1)) (x d : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t (x-d))
    (hV : isCellVertex (pairRows s t) (pairLevels t d) x)
    (hT : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d)))) :
    (∑ k : levelsOf s x, fiberSpan s x k) + (∑ k : levelsOf t (x-d), fiberSpan t (x-d) k)=n := by
  rw [total_fiber_spans s x hs,total_fiber_spans t (x-d) ht,←Fintype.card_sum]
  exact (Fintype.card_congr (activeSumChart s t d x)).trans (pairVertexChart_card s t d ⟨x,hV⟩ hT)

#print axioms block_nullities_total
end KiwiLean.Speyer.Structure.Cells
