module

public import KiwiLean.SpeyerP2bcSupport.ActualDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Set Matroid Polynomial
open scoped Classical BigOperators Polynomial
variable {E : Type*} [Finite E]

theorem rankSplit_restrict_dual_left {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) : M✶ ↾ A = (M ↾ A)✶ := by
  apply matroid_eq_of_zRanks (by simp)
  intro X hx
  have hxA : X⊆A := hx
  have HA : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
  have H := zRank_dual_add M (hxA.trans HA)
  have J := zRank_dual_add (M ↾ A) hxA
  have D : M.E\X=(A\X)∪B := by
    rw [←h.2.2.2.1,Set.union_sdiff_distrib]
    refine congrArg (fun S=> (A\X)∪S) ?_
    ext x; exact ⟨And.left,fun hx=>⟨hx,fun hy=>Set.disjoint_left.mp h.2.2.1 (hxA hy) hx⟩⟩
  have C := rank_split_additive (by simp [zRank]) (zRank_submod M) h.2.2.1
    (h.2.2.2.2.trans (congrArg (zRank M) h.2.2.2.1).symm)
    (Set.sdiff_subset : A\X⊆A) (Subset.rfl : B⊆B)
  have R (Y : Set E) (hY : Y⊆A) : zRank (M ↾ A) Y=zRank M Y := by
    simp [zRank,M.restrict_eRk_eq hY]
  rw [restrict_ground_eq,R _ Subset.rfl,R _ sdiff_subset] at J
  rw [D,C,←h.2.2.2.2] at H
  have H₂ : zRank (M✶ ↾ A) X=zRank M✶ X := by simp [zRank,M✶.restrict_eRk_eq hxA]
  omega

theorem actualG_dual_for_penultimate (M : Matroid E) : actualG M✶=actualG M := by
  induction hk : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hE : M.E.Nonempty
    · by_cases hc : cleanGround M
      · by_cases hm : CircuitConnected M
        · exact actualG_dual_connected M hm (cleanGround_size_two hc hE)
        · have H : ¬RankIsConnected M := hm ∘ (rankConnected_iff_circuitConnected M).mp
          unfold RankIsConnected RankConnected at H
          push Not at H
          obtain ⟨A,B,h⟩ := H
          have ha : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
          have hb : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
          have ua : A.ncard<k := by
            rw [←hk]
            refine ncard_lt_ncard (ha.ssubset_of_ne ?_) (Set.toFinite _)
            intro eq
            obtain ⟨x,hx⟩ := h.2.1
            exact Set.disjoint_left.mp h.2.2.1 (eq.symm ▸ hb hx) hx
          have ub : B.ncard<k := by
            rw [←hk]
            refine ncard_lt_ncard (hb.ssubset_of_ne ?_) (Set.toFinite _)
            intro eq
            obtain ⟨x,hx⟩ := h.1
            exact Set.disjoint_left.mp h.2.2.1 hx (eq.symm ▸ ha hx)
          rw [actualG_rankSplit ((rankSplit_dual_iff M A B).mpr h) (cleanGround_dual hc),
            actualG_rankSplit h hc,rankSplit_restrict_dual_left h,rankSplit_restrict_dual_left (rankSplit_swap h),
            ih A.ncard ua (M ↾ A) rfl,ih B.ncard ub (M ↾ B) rfl]
      · have d : ¬ cleanGround M✶ := fun h=>hc (by simpa using cleanGround_dual h)
        simp [actualG,hE.ne_empty,hc,d]
    · have h : M.E=∅ := not_nonempty_iff_eq_empty.mp hE
      simp [actualG,h]

#print axioms actualG_dual_for_penultimate
end KiwiLean.Speyer.Structure.Penultimate
