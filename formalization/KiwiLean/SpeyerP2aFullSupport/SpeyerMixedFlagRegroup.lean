module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedGlobalVertices

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def tiedDen (s : FinOrder (n+1)) (x : RealZeroSum n) (z : Fin (n+1) → ℝ) : ℝ :=
  ∏ i : ↥(tiedIndices (orderRow s) x), (z (s i.val.succ)-z (s i.val.castSucc))

theorem active_pair_den (s t : FinOrder (n+1)) (d x : RealZeroSum n) (z : Fin (n+1) → ℝ) :
    (∏ j : ↥(active (pairRows s t) (pairLevels t d) x),
      -(z (pairEdgeLeft s t j.val)-z (pairEdgeRight s t j.val))) =
      tiedDen s x z * tiedDen t (x-d) z := by
  rw [←(activeSumChart s t d x).prod_comp, Fintype.prod_sum_type]
  simp only [tiedDen,activeSumChart,Equiv.coe_fn_mk, pairEdgeLeft,pairEdgeRight,
    Sum.elim_inl,Sum.elim_inr,neg_sub]

theorem pairPairingSum_reindex (s t : FinOrder (n+1)) (d : RealZeroSum n) (z : Fin (n+1) → ℝ) :
    pairPairingSum s t d z = ∑ x ∈ pointsPair s t d, (tiedDen s x z * tiedDen t (x-d) z)⁻¹ := by
  unfold pairPairingSum
  simp only [active_pair_den]
  exact (Finset.sum_subtype (pointsPair s t d)
    (fun x => Set.Finite.mem_toFinset (finite_cell_vertices (pairRows s t) (pairLevels t d)))
    (fun x => (tiedDen s x z * tiedDen t (x-d) z)⁻¹)).symm

theorem mixed_flag_regroup (z : Fin (n+1) → ℝ) (hz : Function.Injective z)
    (F G : FinOrder (n+1) → ℝ) :
    ∃ d : RealZeroSum n,
      (∀ s t : FinOrder (n+1), ∀ x : RealZeroSum n,
        Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
          (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d)))) ∧
      (∑ s, F s * G s * (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹) =
        ∑ x∈allPairPoints d,
          (∑ s, if refinesPoint s x then F s/(tiedDen s x z) else 0) *
          (∑ t, if refinesPoint t (x-d) then G t/(tiedDen t (x-d) z) else 0) := by
  obtain ⟨d,tr,H⟩ := mixed_double_localization z hz F G
  refine ⟨d,tr,?_⟩
  rw [←H]
  trans (∑ s, ∑ t, ∑ x∈pointsPair s t d, (F s / tiedDen s x z) * (G t / tiedDen t (x-d) z))
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [pairPairingSum_reindex, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    ring
  · exact regroup_pair_points (fun s t => pointsPair s t d) (allPairPoints d) refinesPoint
      (fun t x => refinesPoint t (x-d)) (fun s x => F s/tiedDen s x z) (fun t x => G t/tiedDen t (x-d) z)
      (fun s t x => mem_pointsPair_iff s t d x)

#print axioms mixed_flag_regroup
end KiwiLean.Speyer.Structure.Cells
