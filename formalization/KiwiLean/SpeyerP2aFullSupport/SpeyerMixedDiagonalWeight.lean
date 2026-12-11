module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedDiagonal

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def pairPairingSum (s t : FinOrder (n+1)) (d : RealZeroSum n) (z : Fin (n+1) → ℝ) : ℝ :=
  let a := pairRows s t
  let b := pairLevels t d
  ∑ x : Vertices a b, (∏ j : ↥(active a b x.val),
    -(z (pairEdgeLeft s t j.val)-z (pairEdgeRight s t j.val)))⁻¹

theorem transverse_shift_no_ties (s : FinOrder (n+1)) (d : RealZeroSum n)
    (tr : ∀ x : RealZeroSum n, Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
      (tiedSpan (orderRow s) (tiedIndices (orderRow s) (x-d)))) :
    ∀ j, orderRow s j d ≠ 0 := by
  intro j hj
  apply (orderRow_independent s).ne_zero j
  have E : orderRow s j ∈ tiedSpan (orderRow s) (tiedIndices (orderRow s) 0) :=
    Submodule.subset_span ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,map_zero _⟩,rfl⟩
  have F : orderRow s j ∈ tiedSpan (orderRow s) (tiedIndices (orderRow s) (0-d)) :=
    Submodule.subset_span ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [zero_sub,map_neg,hj,neg_zero]⟩,rfl⟩
  exact Submodule.disjoint_def.mp (tr 0) _ E F

theorem diagonal_pairing_sum (s : FinOrder (n+1)) (d : RealZeroSum n) (z : Fin (n+1) → ℝ)
    (hd : ∀ i, orderRow s i d ≠ 0) :
    pairPairingSum s s d z = (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹ := by
  obtain ⟨x,hx,e,he⟩ := diagonal_vertex_bijection s d hd
  unfold pairPairingSum
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · congr 1
    rw [←e.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    rw [(he i).1,(he i).2,neg_sub]
  · intro j _ hj
    exact (hj (hx j)).elim

#print axioms diagonal_pairing_sum
end KiwiLean.Speyer.Structure.Cells
