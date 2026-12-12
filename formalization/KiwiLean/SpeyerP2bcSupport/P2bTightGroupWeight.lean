module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveIntrinsicGroup
public import KiwiLean.SpeyerP2bcSupport.P2bTightWeightNonneg

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem intrinsicReserve_deficit_bounds (M : Matroid E) (hme : M.E.Nonempty)
    (hn : ∀ i∈M.E,M.IsNonloop i) (hp : intrinsicReserve M≠0) :
    rankDeficit M M.E ≤ 1 ∧
      ∀ X⊆M.E, X.Nonempty → rankDeficit M M.E ≤ rankDeficit M X := by
  let D := diagonalDilworth M hn
  have E' : zRank D M.E=2*zRank M M.E-1 := intrinsicReserve_nonzero_expected M hme hn hp
  have gd : D.E=M.E := rfl
  have bd := (zRank_le_zCard D M.E)
  unfold rankDeficit
  refine ⟨by omega,?_⟩
  intro X hx hX
  have Eh := sdiff_union_of_subset hx
  have qr' := rank_bound_union_by_card D X (M.E\X)
  rw [union_comm,Eh] at qr'
  change zRank D M.E ≤ zRank D X+zCard (M.E\X) at qr'
  have K : zRank D X ≤ 2*zRank M X-1 := diagonal_rank_le_part M hn X hx hX
  have C' := zCard_union (disjoint_sdiff_right : Disjoint X (M.E\X))
  rw [union_comm,Eh] at C'
  omega

theorem intrinsic_group_weight (M : Matroid E) (hcon : CircuitConnected M)
    {B H R : Set E} (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hn : ∀ i∈(M ↾ H).E,(M ↾ H).IsNonloop i) (hp : intrinsicReserve (M ↾ H)≠0) :
    let _ := Fintype.ofFinite (Set E)
    (∑ X∈Finset.univ.filter (TightFullLoss M B H),
      intrinsicReserve (M ↾ X) * (rankDeficit M X+zCard (R∩X):ℤ) * (-signedRankTop (M ／ X))) =
      intrinsicReserve (M ↾ H)*(-signedRankTop (M ／ H))*tightReceiverWeight M B H R := by
  intro inst
  let : Fintype (Set E) := inst
  let N := M ↾ H
  have Hr (X : Set E) (hx : X⊆H) : rankDeficit N X=rankDeficit M X := by
    change 2*zRank (M ↾ H) X-zCard X = _
    simp only [rankDeficit,zRank,M.restrict_eRk_eq hx]
  obtain ⟨hb,hbound⟩ := intrinsicReserve_deficit_bounds N hH hn hp
  have eg : N.E=H := restrict_ground_eq
  have hb' : rankDeficit M H ≤ 1 := (Hr H Subset.rfl).symm ▸ (eg ▸ hb)
  have bd (X : Set E) (hx : X⊆H) (hne : X.Nonempty) : rankDeficit M H ≤ rankDeficit M X := by
    rw [←Hr H Subset.rfl,←Hr X hx,←eg]
    exact hbound X hx hne
  calc
    _ = ∑ X∈Finset.univ.filter (TightFullLoss M B H),
      intrinsicReserve (M ↾ H)*(-signedRankTop (M ／ H)) *
        (((rankDeficit M X+zCard (R∩X):ℤ):ℝ)*signedRankTop ((M ↾ H) ／ X)) := by
      apply Finset.sum_congr rfl
      intro X hx
      have ht := (Finset.mem_filter.mp hx).2
      have tr : rankDeficit N X=rankDeficit N N.E := by
        rw [eg,Hr X ht.2.1.1,Hr H Subset.rfl,ht.2.2]
      have K := intrinsicReserve_tight_eq N (eg.symm ▸ ht.2.1.1) ht.1 hn hp tr
      rw [restrict_restrict_eq M ht.2.1.1] at K
      rw [←K,signedRankTop_fullLoss_group M ht.2.1 hB hd hE]
      ring
    _ = _ := by
      rw [←Finset.mul_sum,weighted_tight_terminal_sum_eq_indicators M hcon hB hH hd hE hb' bd R]
      rfl

#print axioms intrinsic_group_weight
end KiwiLean.Speyer.Structure.Cells
