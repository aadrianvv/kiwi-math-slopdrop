module

public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop
public import KiwiLean.SpeyerP2bcSupport.ActualDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rankTop_mul_on_rankSplit (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hc : cleanGround M) :
    rankTop M = rankTop (M ↾ A) * rankTop (M ↾ B) := by
  let L := M ↾ A
  let R := M ↾ B
  have r : L.eRank.toNat+R.eRank.toNat=M.eRank.toNat := by
    have H := h.2.2.2.2
    have qL : zRank L L.E=zRank M A := by unfold L zRank; rw [restrict_ground_eq,restrict_eRk_eq _ Subset.rfl]
    have qR : zRank R R.E=zRank M B := by unfold R zRank; rw [restrict_ground_eq,restrict_eRk_eq _ Subset.rfl]
    rw [←qL,←qR] at H
    unfold zRank at H
    simp only [eRk_ground] at H
    omega
  rw [rankTop,actualG_rankSplit h hc,←r]
  change (actualG L*actualG R).coeff (L.eRank.toNat+R.eRank.toNat) = _
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr
    (fun _ hi=>actualG_coeff_zero_above_rank L hi)) (natDegree_le_iff_coeff_eq_zero.mpr
    (fun _ hi=>actualG_coeff_zero_above_rank R hi))]
  rfl

theorem zRank_split_for_subset (M : Matroid E) {A B X : Set E}
    (h : RankSplit (zRank M) M.E A B) (hX : X⊆M.E) :
    zRank M X = zRank (M ↾ A) (X∩A) + zRank (M ↾ B) (X∩B) := by
  have U : (X∩A)∪(X∩B)=X := by
    rw [←inter_union_distrib_left,h.2.2.2.1,inter_eq_left.mpr hX]
  have R := rank_split_additive (by simp [zRank]) (zRank_submod M) h.2.2.1
    (by rw [h.2.2.2.1]; exact h.2.2.2.2) (inter_subset_right : X∩A⊆A) (inter_subset_right : X∩B⊆B)
  rw [U] at R
  simpa only [zRank,restrict_eRk_eq _ (inter_subset_right : X∩A⊆A),
      restrict_eRk_eq _ (inter_subset_right : X∩B⊆B)] using R

theorem ncard_split_for_subset (M : Matroid E) {A B X : Set E}
    (h : RankSplit (zRank M) M.E A B) (hX : X⊆M.E) :
    X.ncard = (X∩A).ncard + (X∩B).ncard := by
  have U : (X∩A)∪(X∩B)=X := by
    rw [←inter_union_distrib_left,h.2.2.2.1,inter_eq_left.mpr hX]
  exact (congrArg Set.ncard U).symm.trans (ncard_union_eq (h.2.2.1.mono inter_subset_right inter_subset_right))

theorem rankTop_crowd_bound (M : Matroid E) (hp : rankTop M ≠ 0) (X : Set E)
    (hx : X⊆M.E) :
    (X.ncard:ℤ)-2*zRank M X ≤ (M.E.ncard:ℤ)-2*zRank M M.E ∧
    ((X.ncard:ℤ)-2*zRank M X = (M.E.ncard:ℤ)-2*zRank M M.E →
      zRank M X + zRank M (M.E\X) = zRank M M.E) := by
  induction hN : M.E.ncard using Nat.strong_induction_on generalizing M X with
  | h k ih =>
    rw [←hN]
    by_cases h0 : X=∅
    · have hrc := rank_corank_card_finite M
      have hR : M.eRank.toNat ≤ M✶.eRank.toNat := by
        by_contra! h
        exact hp (actualG_coeff_zero_above_corank M h)
      refine ⟨?_,?_⟩
      · have P : (0:ℤ) ≤ (M.E.ncard:ℤ)-2*(M.eRank.toNat:ℤ) := by omega
        simpa [h0,zRank] using P
      · intro _
        simp [h0,zRank]
    by_cases h1 : X=M.E
    · simp [h1,zRank]
    by_cases hm : CircuitConnected M
    · have H : ¬((M.E.ncard:ℤ)-2*zRank M M.E ≤ (X.ncard:ℤ)-2*zRank M X) := fun H =>
        hp (rankTop_zero_of_crowded_proper M hm X (hx.ssubset_of_ne h1)
          (Set.nonempty_iff_ne_empty.mpr h0) H)
      exact ⟨le_of_lt (lt_of_not_ge H),fun H' => (H H'.ge).elim⟩
    have he : M.E.Nonempty := (Set.nonempty_iff_ne_empty.mpr h0).mono hx
    have hc : cleanGround M := by
      by_contra h
      apply hp
      simp [rankTop,actualG,he.ne_empty,h]
    have H : ¬RankIsConnected M := hm ∘ (rankConnected_iff_circuitConnected M).mp
    unfold RankIsConnected RankConnected at H
    push Not at H
    obtain ⟨A,B,h⟩ := H
    let L := M ↾ A
    let R := M ↾ B
    have hA : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
    have hB : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
    have lGround : L.E=A := restrict_ground_eq
    have rGround : R.E=B := restrict_ground_eq
    have na : L.E.ncard<k := by
      rw [lGround,←hN]
      refine ncard_lt_ncard (hA.ssubset_of_ne ?_)
      intro e
      obtain ⟨x,hx⟩ := h.2.1
      exact (Set.disjoint_left.mp h.2.2.1) (e.symm ▸ hB hx) hx
    have nb : R.E.ncard<k := by
      rw [rGround,←hN]
      refine ncard_lt_ncard (hB.ssubset_of_ne ?_)
      intro e
      obtain ⟨x,hx⟩ := h.1
      exact (Set.disjoint_left.mp h.2.2.1) hx (e.symm ▸ hA hx)
    have hprod := rankTop_mul_on_rankSplit M h hc
    change rankTop M=rankTop L*rankTop R at hprod
    rw [hprod] at hp
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hp
    have HL := ih L.E.ncard na L hl (X∩A) (lGround ▸ inter_subset_right) rfl
    have HR := ih R.E.ncard nb R hr (X∩B) (rGround ▸ inter_subset_right) rfl
    have GX := zRank_split_for_subset M h hx
    have GE := zRank_split_for_subset M h (show M.E⊆M.E from Subset.rfl)
    rw [inter_eq_right.mpr hA,inter_eq_right.mpr hB,←lGround,←rGround] at GE
    have NX := ncard_split_for_subset M h hx
    have NE := ncard_split_for_subset M h (show M.E⊆M.E from Subset.rfl)
    rw [inter_eq_right.mpr hA,inter_eq_right.mpr hB,←lGround,←rGround] at NE
    change zRank M X=zRank L (X∩A)+zRank R (X∩B) at GX
    change zRank M M.E=zRank L L.E+zRank R R.E at GE
    refine ⟨by omega,?_⟩
    intro eq
    have hl := HL.2 (by omega)
    have hr := HR.2 (by omega)
    have Y := zRank_split_for_subset M h (show M.E\X⊆M.E from sdiff_subset)
    have Lx : (M.E\X)∩A=L.E\(X∩A) := by
      rw [lGround]
      ext i
      have h := @hA i
      simp only [mem_inter_iff,mem_sdiff]
      tauto
    have Rx : (M.E\X)∩B=R.E\(X∩B) := by
      rw [rGround]
      ext i
      have h := @hB i
      simp only [mem_inter_iff,mem_sdiff]
      tauto
    rw [Lx,Rx] at Y
    change zRank M (M.E\X)=zRank L (L.E\(X∩A))+zRank R (R.E\(X∩B)) at Y
    omega

#print axioms rankTop_crowd_bound
end KiwiLean.Speyer.Structure.Cells
