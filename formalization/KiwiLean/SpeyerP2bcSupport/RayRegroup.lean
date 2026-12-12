module

public import KiwiLean.SpeyerP2bcSupport.RaySupport

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid Polynomial
open scoped BigOperators Classical

/-- Only ray versus wall intersections need to be evaluated on the positive
branch. The identity still uses signed local contributions. -/
theorem penultimate_ray_regroup {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (hM : CircuitConnected M) (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    ∃ d : RealZeroSum (n+1),
      (actualG M).coeff (M.eRank.toNat-1) =
        (-1 : ℝ)^M.eRank.toNat * ∑ x ∈ (allPairPoints d).filter (fun x =>
          ∃ s t : FinOrder (n+2), refinesPoint s x ∧ refinesPoint t (x-d) ∧
            Fintype.card (levelsOf s x) = 2 ∧
            Fintype.card ↥(tiedIndices (orderRow t) (x-d)) = 1),
          (∑ s, if refinesPoint s x then penultimateQWeight M s z / tiedDen s x z else 0) *
          (∑ t, if refinesPoint t (x-d) then
            (basisFactor (orderBasisFlag M t) (z ∘ t)).coeff 1 / tiedDen t (x-d) z else 0) := by
  obtain ⟨d,hD,h⟩ := penultimate_exact_regroup M hG hM hr z hz
  refine ⟨d,h.trans ?_⟩
  congr 1
  symm
  apply Finset.sum_filter_of_ne
  intro x hx hn
  obtain ⟨⟨s,t⟩,_,Hst⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_,hs,ht⟩ := (mem_pointsPair_iff s t d x).mp Hst
  have P := (Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d))).mp Hst
  obtain ⟨hQ,hB⟩ := mul_ne_zero_iff.mp hn
  exact ⟨s,t,hs,ht,penultimate_ray_support M hG hC hr z hz s t x d hs ht P (hD s t x) hQ hB⟩

#print axioms penultimate_ray_regroup
end KiwiLean.Speyer.Structure.Cells
