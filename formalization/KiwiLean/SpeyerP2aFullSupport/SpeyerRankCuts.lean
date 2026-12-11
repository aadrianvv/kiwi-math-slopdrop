module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set

variable {E : Type*}

def RankSplit (r : Set E → ℤ) (G A B : Set E) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = G ∧ r A + r B = r G

def RankConnected (r : Set E → ℤ) (G : Set E) : Prop :=
  ∀ A B, ¬ RankSplit r G A B

def Submodular (r : Set E → ℤ) : Prop :=
  ∀ X Y, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y

theorem rank_split_additive {r : Set E → ℤ} (h0 : r ∅ = 0)
    (hs : Submodular r) {A B X Y : Set E} (hAB : Disjoint A B)
    (hr : r A + r B = r (A ∪ B)) (hX : X ⊆ A) (hY : Y ⊆ B) :
    r (X ∪ Y) = r X + r Y := by
  have P₁ : (A ∪ Y) ∩ B = Y := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hAB,
      empty_union, inter_eq_left.mpr hY]
  have P₂ : (A ∪ Y) ∪ B = A ∪ B := by rw [union_assoc, union_eq_right.mpr hY]
  have P₃ : (X ∪ Y) ∩ A = X := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hX,
      disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hY), union_empty]
  have P₄ : (X ∪ Y) ∪ A = A ∪ Y := by
    rw [union_right_comm, union_eq_right.mpr hX]
  have h₁ := hs (A ∪ Y) B
  have h₂ := hs (X ∪ Y) A
  have h₃ := hs X Y
  rw [P₁,P₂] at h₁
  rw [P₃,P₄] at h₂
  rw [disjoint_iff_inter_eq_empty.mp (hAB.mono hX hY),h0] at h₃
  omega

theorem rank_disconnect_delete {r : Set E → ℤ} {G : Set E} {e : E}
    (hconn : RankConnected r (insert e G)) (he : e ∉ G)
    (hG : r (insert e G) = r G)
    {A B : Set E} (h : RankSplit r G A B) :
    r A ≠ r (insert e A) ∧ r B ≠ r (insert e B) := by
  rcases h with ⟨ha,hb,hd,hu,hr⟩
  have haG : A ⊆ G := by rw [← hu]; exact subset_union_left
  have hbG : B ⊆ G := by rw [← hu]; exact subset_union_right
  constructor
  · intro hA
    apply hconn (insert e A) B
    refine ⟨⟨e,mem_insert e A⟩,hb,?_,?_,by omega⟩
    · exact disjoint_insert_left.mpr ⟨fun h => he (hbG h),hd⟩
    · rw [insert_union,hu]
  · intro hB
    apply hconn A (insert e B)
    refine ⟨ha,⟨e,mem_insert e B⟩,?_,?_,by omega⟩
    · exact disjoint_insert_right.mpr ⟨fun h => he (haG h),hd⟩
    · rw [union_insert,hu]

#print axioms rank_split_additive
#print axioms rank_disconnect_delete

theorem rank_span_up {r : Set E → ℤ} (hm : Monotone r) (hs : Submodular r)
    {e : E} {X Y : Set E} (hXY : X ⊆ Y) (he : e ∉ Y)
    (h : r (insert e X) = r X) : r (insert e Y) = r Y := by
  have H := hs (insert e X) Y
  have hI : insert e X ∩ Y = X := by
    ext x
    simp only [mem_inter_iff, mem_insert_iff]
    grind
  have hU : insert e X ∪ Y = insert e Y := by rw [insert_union,union_eq_right.mpr hXY]
  rw [hI,hU,h] at H
  have H' := hm (subset_insert e Y)
  omega

theorem rank_slice_pos {r : Set E → ℤ} (h0 : r ∅ = 0)
    (hm : Monotone r) (hs : Submodular r) {G A B X Y : Set E} {e : E}
    (hconn : RankConnected r (insert e G)) (he : e ∉ G)
    (hrG : r (insert e G) = r G) (hAB : RankSplit r G A B)
    (hd : Disjoint X Y) (hu : X ∪ Y = G)
    (hx : r (insert e X) = r X) (hy : r (insert e Y) = r Y) :
    r A < r (A ∩ X) + r (A ∩ Y) := by
  rcases hAB with ⟨ha,hb,hab,habu,hr⟩
  have hsG : B ⊆ G := by rw [← habu]; exact subset_union_right
  have hpart : (A ∩ X) ∪ (A ∩ Y) = A := by
    rw [← inter_union_distrib_left,hu,← habu,inter_eq_left.mpr subset_union_left]
  have hsub := hs (A ∩ X) (A ∩ Y)
  rw [disjoint_iff_inter_eq_empty.mp (hd.mono inter_subset_right inter_subset_right),h0,hpart,
    zero_add] at hsub
  by_contra! hle
  have hzero : r (A ∩ X) + r (A ∩ Y) = r A := by omega
  have hY : (A ∩ Y).Nonempty := by
    by_contra! hno
    have hYB : Y ⊆ B := by rw [← hu] at habu; grind
    exact (rank_disconnect_delete hconn he hrG ⟨ha,hb,hab,habu,hr⟩).2
      (rank_span_up hm hs hYB (fun h => he (hsG h)) hy).symm
  let Z := (A ∩ X) ∪ B
  have hZB : B ⊆ Z := subset_union_right
  have hXZ : X ⊆ Z := by dsimp [Z]; rw [← hu] at habu; grind
  have hZU : Z ∪ (A ∩ Y) = G := by dsimp [Z]; rw [union_right_comm, hpart,habu]
  have hZD : Disjoint Z (A ∩ Y) :=
    disjoint_union_left.mpr
      ⟨hd.mono inter_subset_right inter_subset_right, hab.symm.mono_right inter_subset_left⟩
  have hZr : r Z = r (A ∩ X) + r B :=
    rank_split_additive h0 hs hab (by rw [habu]; exact hr) inter_subset_left Subset.rfl
  have hsplit : RankSplit r G Z (A ∩ Y) :=
    ⟨hb.mono hZB,hY,hZD,hZU,by omega⟩
  have heZ : e ∉ Z := fun h => he (hZU ▸ mem_union_left _ h)
  exact (rank_disconnect_delete hconn he hrG hsplit).1 (rank_span_up hm hs hXZ heZ hx).symm

theorem rank_contract_connected_of_delete_split {r k : Set E → ℤ} (h0 : r ∅ = 0)
    (hm : Monotone r) (hs : Submodular r) {G A B : Set E} {e : E}
    (hconn : RankConnected r (insert e G)) (he : e ∉ G)
    (hrG : r (insert e G) = r G) (hAB : RankSplit r G A B)
    (hstep : ∀ X ⊆ G, r (insert e X) ≤ r X + 1)
    (hk : ∀ X ⊆ G, k X + 1 = r (insert e X)) : RankConnected k G := by
  intro X Y hh
  rcases hh with ⟨hx,hy,hd,hu,hr⟩
  have hxG : X ⊆ G := by rw [← hu]; exact subset_union_left
  have hyG : Y ⊆ G := by rw [← hu]; exact subset_union_right
  have hsx := hstep X hxG
  have hsy := hstep Y hyG
  have hmx := hm (subset_insert e X)
  have hmy := hm (subset_insert e Y)
  have hcx := hk X hxG
  have hcy := hk Y hyG
  have hcg := hk G Subset.rfl
  have hsub := hs X Y
  rw [disjoint_iff_inter_eq_empty.mp hd,h0,zero_add,hu] at hsub
  by_cases heq : r X + r Y = r G
  · have hnot := rank_disconnect_delete hconn he hrG ⟨hx,hy,hd,hu,heq⟩
    omega
  have heqx : r (insert e X) = r X := by omega
  have heqy : r (insert e Y) = r Y := by omega
  have hp := rank_slice_pos h0 hm hs hconn he hrG hAB hd hu heqx heqy
  rcases hAB with ⟨ha,hb,hab,habu,hrs⟩
  have hb' : RankSplit r G B A := ⟨hb,ha,hab.symm,by rwa [union_comm],by omega⟩
  have hq := rank_slice_pos h0 hm hs hconn he hrG hb' hd hu heqx heqy
  have heq' : r A + r B = r (A ∪ B) := by rwa [habu]
  have hX' := rank_split_additive h0 hs hab heq' (X:=A ∩ X) (Y:=B ∩ X) inter_subset_left inter_subset_left
  have hY' := rank_split_additive h0 hs hab heq' (X:=A ∩ Y) (Y:=B ∩ Y) inter_subset_left inter_subset_left
  rw [← union_inter_distrib_right,habu, inter_eq_right.mpr hxG] at hX'
  rw [← union_inter_distrib_right,habu, inter_eq_right.mpr hyG] at hY'
  omega

#print axioms rank_contract_connected_of_delete_split

section Matroid
open Matroid
variable [Finite E]

noncomputable def zRank (M : Matroid E) (X : Set E) : ℤ := M.eRk X |>.toNat

theorem finite_eRk (M : Matroid E) (X : Set E) : M.eRk X ≠ ⊤ :=
  (RankFinite.isRkFinite X : M.IsRkFinite X).eRk_lt_top.ne

theorem zRank_mono (M : Matroid E) : Monotone (zRank M) :=
  fun _ Y h => Int.ofNat_le.mpr (ENat.toNat_le_toNat (M.eRk_mono h) (finite_eRk M Y))

theorem zRank_submod (M : Matroid E) : Submodular (zRank M) := by
  intro X Y
  have H := ENat.toNat_le_toNat (M.eRk_submod X Y)
    (by simp)
  rw [ENat.toNat_add (finite_eRk M _) (finite_eRk M _),
    ENat.toNat_add (finite_eRk M _) (finite_eRk M _)] at H
  unfold zRank
  exact_mod_cast H

theorem zRank_insert_le (M : Matroid E) (e : E) (X : Set E) :
    zRank M (insert e X) ≤ zRank M X + 1 := by
  have H := ENat.toNat_le_toNat (M.eRk_insert_le_add_one e X)
    (by simp)
  rw [ENat.toNat_add (finite_eRk M X) (by simp)] at H
  simp only [ENat.toNat_one] at H
  unfold zRank
  exact_mod_cast H

theorem zRank_contract_singleton (M : Matroid E) {e : E} (he : M.IsNonloop e)
    {X : Set E} (hx : X ⊆ M.E \ {e}) :
    zRank (M ／ {e}) X + 1 = zRank M (insert e X) := by
  obtain ⟨I,hI⟩ := (M ／ {e}).exists_isBasis X (by simpa using hx)
  have hB := he.indep.union_isBasis_union_of_contract_isBasis hI
  have hs : Disjoint I ({e} : Set E) := by
    refine disjoint_left.mpr fun x hxI hxE => ?_
    exact (hx (hI.subset hxI)).2 hxE
  have hC : M.eRk (insert e X) = (M ／ {e}).eRk X + 1 := by
    rw [← union_singleton, hB.eRk_eq_encard, Set.encard_union_eq hs, hI.eRk_eq_encard]
    simp
  have H := congrArg ENat.toNat hC
  rw [ENat.toNat_add (finite_eRk _ _) (by simp)] at H
  unfold zRank
  simp only [ENat.toNat_one] at H
  omega

def RankIsConnected (M : Matroid E) : Prop := RankConnected (zRank M) M.E

theorem contract_rankConnected_and_restrict_of_delete_split (M : Matroid E) {e : E}
    (he : e ∈ M.E) (hm : RankIsConnected M) {A B : Set E}
    (hAB : RankSplit (zRank (M ＼ {e})) (M.E \ {e}) A B) :
    RankIsConnected (M ／ {e}) ∧
      (M ／ {e}) ↾ A = (M ＼ {e}) ↾ A ∧
      (M ／ {e}) ↾ B = (M ＼ {e}) ↾ B := by
  let G := M.E \ {e}
  have hG : insert e G = M.E := by ext x; simp [G]; grind
  have hne : e ∉ G := by simp [G]
  rcases hAB with ⟨hA,hB,hd,hu,hr⟩
  change A ∪ B = G at hu
  change zRank (M ＼ {e}) A + zRank (M ＼ {e}) B = zRank (M ＼ {e}) G at hr
  have haG : A ⊆ G := by rw [← hu]; exact subset_union_left
  have hbG : B ⊆ G := by rw [← hu]; exact subset_union_right
  have hdel (X : Set E) (hx : X ⊆ G) : zRank (M ＼ {e}) X = zRank M X := by
    unfold zRank
    rw [M.delete_eq_restrict, M.restrict_eRk_eq hx]
  rw [hdel A haG,hdel B hbG,hdel G Subset.rfl] at hr
  have hgm : G.Nonempty := hA.mono haG
  have hdead : zRank M {e} + zRank M G ≠ zRank M (insert e G) := by
    intro h
    apply hm {e} G
    exact ⟨⟨e,by simp⟩,hgm,disjoint_singleton_left.mpr hne,
      (singleton_union.trans hG),h.trans (congrArg (zRank M) hG)⟩
  have hmono := zRank_mono M (subset_insert e G)
  have hupper := zRank_insert_le M e G
  have hs' := M.eRk_singleton_le e
  have hs0 : zRank M {e} ≤ 1 := by
    have H := ENat.toNat_le_toNat hs' (by simp)
    simp only [ENat.toNat_one] at H
    unfold zRank
    omega
  have hs1 : 0 ≤ zRank M {e} := by exact Int.natCast_nonneg _
  have hsub := zRank_submod M {e} G
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hne),
    singleton_union] at hsub
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have hsingle : zRank M {e} = 1 := by omega
  have hsame : zRank M (insert e G) = zRank M G := by omega
  have hnonloop : M.IsNonloop e := by
    apply eRk_singleton_eq_one_iff.mp
    have H : (M.eRk {e}).toNat = 1 := by unfold zRank at hsingle; omega
    have H' := ENat.natCast_toNat (finite_eRk M {e})
    rw [H] at H'
    exact H'.symm
  have hh : RankConnected (zRank M) (insert e G) := by rwa [hG]
  have hdAB : RankSplit (zRank M) G A B := ⟨hA,hB,hd,hu,hr⟩
  refine ⟨rank_contract_connected_of_delete_split h0 (zRank_mono M) (zRank_submod M)
    hh hne hsame hdAB (fun X _ => zRank_insert_le M e X)
    (fun _ hx => zRank_contract_singleton M hnonloop hx),?_⟩
  have hspan := rank_disconnect_delete hh hne hsame hdAB
  have restr (Z : Set E) (hz : Z ⊆ G) (hzsp : zRank M Z ≠ zRank M (insert e Z)) :
      (M ／ {e}) ↾ Z = (M ＼ {e}) ↾ Z := by
    refine Matroid.ext_indep (M₁:=(M ／ {e}) ↾ Z) (M₂:=(M ＼ {e}) ↾ Z) rfl ?_
    intro I hI
    change I ⊆ Z at hI
    have hiG := hI.trans hz
    have hi_inc : zRank M (insert e I) = zRank M I + 1 := by
      have h := zRank_mono M (subset_insert e I)
      have h' := zRank_insert_le M e I
      have hne' : zRank M (insert e I) ≠ zRank M I := fun heq =>
        hzsp (rank_span_up (zRank_mono M) (zRank_submod M) hI
          (fun h => hne (hz h)) heq).symm
      omega
    have hK := zRank_contract_singleton M hnonloop hiG
    have hD := hdel I hiG
    have heq : zRank (M ／ {e}) I = zRank (M ＼ {e}) I := by omega
    have hToNat : ((M ／ {e}).eRk I).toNat = ((M ＼ {e}).eRk I).toNat := by
      unfold zRank at heq
      omega
    have hRank : (M ／ {e}).eRk I = (M ＼ {e}).eRk I :=
      (ENat.natCast_toNat (finite_eRk _ _)).symm.trans
        ((congrArg (fun m : ℕ => (m:ℕ∞)) hToNat).trans (ENat.natCast_toNat (finite_eRk _ _)))
    rw [Matroid.indep_iff_eRk_eq_encard,Matroid.indep_iff_eRk_eq_encard,
      Matroid.restrict_eRk_eq _ hI,Matroid.restrict_eRk_eq _ hI,hRank]
  exact ⟨restr A haG hspan.1,restr B hbG hspan.2⟩

theorem contract_rankConnected_of_not_delete (M : Matroid E) {e : E} (he : e ∈ M.E)
    (hm : RankIsConnected M) (hD : ¬RankIsConnected (M ＼ {e})) :
    RankIsConnected (M ／ {e}) := by
  unfold RankIsConnected RankConnected at hD
  push Not at hD
  obtain ⟨A,B,hAB⟩ := hD
  exact (contract_rankConnected_and_restrict_of_delete_split M he hm hAB).1

#print axioms contract_rankConnected_and_restrict_of_delete_split
#print axioms contract_rankConnected_of_not_delete

noncomputable def zCard (X : Set E) : ℤ := X.encard.toNat

theorem finite_encard (X : Set E) : X.encard ≠ ⊤ := by
  simpa using Set.finite_univ.subset (Set.subset_univ X)

theorem zCard_union {X Y : Set E} (h : Disjoint X Y) :
    zCard (X ∪ Y) = zCard X + zCard Y := by
  unfold zCard
  rw [Set.encard_union_eq h, ENat.toNat_add (finite_encard _) (finite_encard _)]
  exact Int.natCast_add _ _

theorem zRank_dual_add (M : Matroid E) {X : Set E} (hX : X ⊆ M.E) :
    zRank M✶ X + zRank M M.E = zRank M (M.E \ X) + zCard X := by
  have H := M.eRk_dual_add_eRank X hX
  rw [Matroid.eRank_def] at H
  have H' := congrArg ENat.toNat H
  rw [ENat.toNat_add (finite_eRk _ _) (finite_eRk _ _),
    ENat.toNat_add (finite_eRk _ _) (finite_encard _)] at H'
  unfold zRank zCard
  omega

theorem rankSplit_dual_iff (M : Matroid E) (A B : Set E) :
    RankSplit (zRank M✶) M✶.E A B ↔ RankSplit (zRank M) M.E A B := by
  rw [Matroid.dual_ground]
  unfold RankSplit
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun hd =>
    and_congr_right (fun hu => ?_))))
  have hA : A ⊆ M.E := by rw [← hu]; exact subset_union_left
  have hB : B ⊆ M.E := by rw [← hu]; exact subset_union_right
  have hae : M.E \ A = B := by rw [← hu]; exact union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.mp hd).subset
  have hbe : M.E \ B = A := by rw [← hu]; exact union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp hd).subset
  have ha := zRank_dual_add M hA
  have hb := zRank_dual_add M hB
  have hg := zRank_dual_add M (X:=M.E) Subset.rfl
  have hc := zCard_union hd
  rw [hu] at hc
  rw [hae] at ha
  rw [hbe] at hb
  rw [Set.sdiff_self] at hg
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  omega

theorem rankConnected_dual_iff (M : Matroid E) :
    RankIsConnected M✶ ↔ RankIsConnected M := by
  unfold RankIsConnected RankConnected
  simp only [rankSplit_dual_iff]

theorem delete_rankConnected_of_not_contract (M : Matroid E) {e : E} (he : e ∈ M.E)
    (hm : RankIsConnected M) (hK : ¬RankIsConnected (M ／ {e})) :
    RankIsConnected (M ＼ {e}) := by
  rw [← rankConnected_dual_iff]
  rw [Matroid.dual_delete]
  apply contract_rankConnected_of_not_delete
  · simpa only [Matroid.dual_ground] using he
  · exact (rankConnected_dual_iff M).mpr hm
  · rw [← Matroid.dual_contract,rankConnected_dual_iff]
    exact hK

#print axioms delete_rankConnected_of_not_contract

omit [Finite E] in
theorem zRank_delete_eq (M : Matroid E) {X D : Set E} (h : X ⊆ M.E \ D) :
    zRank (M ＼ D) X = zRank M X := by
  unfold zRank
  rw [M.delete_eq_restrict, M.restrict_eRk_eq h]

theorem zRank_contract_add (M : Matroid E) {C X : Set E} (hC : C ⊆ M.E) (hX : X ⊆ M.E \ C) :
    zRank (M ／ C) X + zRank M C = zRank M (X ∪ C) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis C hC
  have hxI : X ⊆ (M ／ I).E := by
    rw [Matroid.contract_ground]
    exact hX.trans (Set.sdiff_subset_sdiff_right hI.subset)
  obtain ⟨J,hJ⟩ := (M ／ I).exists_isBasis X hxI
  have hB := hI.indep.union_isBasis_union_of_contract_isBasis hJ
  have hij : Disjoint J I := by
    refine disjoint_left.mpr fun x hj hi => ?_
    have hx := hJ.subset_ground (hJ.subset hj)
    exact hx.2 hi
  have hd : X ⊆ (M ／ I).E \ (C \ I) := by
    exact subset_sdiff.mpr ⟨hxI, (subset_sdiff.mp hX).2.mono_right sdiff_subset⟩
  have hz : zRank (M ／ C) X = zRank (M ／ I) X := by
    rw [hI.contract_eq_contract_delete, zRank_delete_eq _ hd]
  rw [hz]
  have hE : (M ／ I).eRk X + M.eRk C = M.eRk (X ∪ C) := by
    rw [hJ.eRk_eq_encard,hI.eRk_eq_encard,← Set.encard_union_eq hij,
      ← hB.eRk_eq_encard, union_comm X I, hI.eRk_eq_eRk_union, union_comm C X]
  have H := congrArg ENat.toNat hE
  rw [ENat.toNat_add (finite_eRk _ _) (finite_eRk _ _)] at H
  unfold zRank
  omega

theorem zRank_partition_minor {M N : Matroid E} (hNM : N ≤m M) {A B : Set E}
    (hd : Disjoint A B) (hu : A ∪ B = M.E) (hr : zRank M A + zRank M B = zRank M M.E)
    {X Y : Set E} (hx : X ⊆ N.E) (hy : Y ⊆ N.E) (hxa : X ⊆ A) (hyb : Y ⊆ B) :
    zRank N (X ∪ Y) = zRank N X + zRank N Y := by
  obtain ⟨C,D,hC,_,_,rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  let CA := C ∩ A
  let CB := C ∩ B
  have hCeq : CA ∪ CB = C := by dsimp [CA,CB]; rw [← inter_union_distrib_left,hu,inter_eq_left.mpr hC]
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have add {U V : Set E} (hU : U ⊆ A) (hV : V ⊆ B) :=
    rank_split_additive h0 (zRank_submod M) hd (by rwa [hu]) hU hV
  have za : zRank M C = zRank M CA + zRank M CB := by
    rw [← hCeq]; exact add inter_subset_right inter_subset_right
  have zx : zRank M (X ∪ C) = zRank M (X ∪ CA) + zRank M CB := by
    have H := add (U:=X ∪ CA) (V:=CB) (union_subset hxa inter_subset_right) inter_subset_right
    rwa [union_assoc,hCeq] at H
  have zy : zRank M (Y ∪ C) = zRank M CA + zRank M (Y ∪ CB) := by
    have H := add (U:=CA) (V:=Y ∪ CB) inter_subset_right (union_subset hyb inter_subset_right)
    rwa [← union_left_comm Y CA CB,hCeq] at H
  have zxy : zRank M ((X ∪ Y) ∪ C) = zRank M (X ∪ CA) + zRank M (Y ∪ CB) := by
    have H := add (U:=X ∪ CA) (V:=Y ∪ CB)
      (union_subset hxa inter_subset_right) (union_subset hyb inter_subset_right)
    rwa [union_union_union_comm,hCeq] at H
  have cX := zRank_contract_add M hC (hX:=hx.trans Set.sdiff_subset)
  have cY := zRank_contract_add M hC (hX:=hy.trans Set.sdiff_subset)
  have cXY := zRank_contract_add M hC (hX:=(union_subset hx hy).trans Set.sdiff_subset)
  rw [zRank_delete_eq _ hx,zRank_delete_eq _ hy,zRank_delete_eq _ (union_subset hx hy)]
  omega

theorem rankConnected_minor_one_side {M N : Matroid E} (hNM : N ≤m M)
    (hN : RankIsConnected N) {A B : Set E} (h : RankSplit (zRank M) M.E A B) :
    N.E ⊆ A ∨ N.E ⊆ B := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  have hu' : (N.E ∩ A) ∪ (N.E ∩ B) = N.E := by
    rw [← inter_union_distrib_left,hu,inter_eq_left.mpr hNM.subset]
  have H := zRank_partition_minor hNM hd hu hr (X:=N.E∩A) (Y:=N.E∩B)
    inter_subset_left inter_subset_left inter_subset_right inter_subset_right
  rw [hu'] at H
  by_contra! hNab
  rcases hNab with ⟨hna,hnb⟩
  have hA : (N.E ∩ A).Nonempty := by
    by_contra! hNo
    apply hnb
    intro x hx
    have hx' : x ∈ N.E ∩ A ∪ N.E ∩ B := hu'.symm ▸ hx
    grind
  have hB : (N.E ∩ B).Nonempty := by
    by_contra! hNo
    apply hna
    intro x hx
    have hx' : x ∈ N.E ∩ A ∪ N.E ∩ B := hu'.symm ▸ hx
    grind
  exact hN _ _ ⟨hA,hB, hd.mono inter_subset_right inter_subset_right,hu',H.symm⟩

#print axioms rankConnected_minor_one_side

theorem matroid_eq_of_zRanks {M N : Matroid E} (hE : M.E = N.E)
    (hR : ∀ X ⊆ M.E, zRank M X = zRank N X) : M = N := by
  refine Matroid.ext_indep hE ?_
  intro I hI
  have H := hR I hI
  unfold zRank at H
  have hToNat : (M.eRk I).toNat = (N.eRk I).toNat := by omega
  have heq : M.eRk I = N.eRk I :=
    (ENat.natCast_toNat (finite_eRk _ _)).symm.trans
      ((congrArg (fun m : ℕ => (m:ℕ∞)) hToNat).trans (ENat.natCast_toNat (finite_eRk _ _)))
  rw [Matroid.indep_iff_eRk_eq_encard,Matroid.indep_iff_eRk_eq_encard,heq]

theorem minor_of_rankSplit_restrict {M N : Matroid E} (hNM : N ≤m M)
    {A B : Set E} (h : RankSplit (zRank M) M.E A B) (hNA : N.E ⊆ A) :
    N ≤m M ↾ A := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  obtain ⟨C,D,hC,_,_,rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  let CA := C ∩ A
  let CB := C ∩ B
  let R := (M ／ C ＼ D).E
  let D' := (A \ CA) \ R
  let N' := (M ↾ A) ／ CA ＼ D'
  have hCA : CA ⊆ A := inter_subset_right
  have hCB : CB ⊆ B := inter_subset_right
  have hRE : R ⊆ M.E \ C := Set.sdiff_subset
  have hRC : R ⊆ A \ CA :=
    subset_sdiff.mpr ⟨hNA,(subset_sdiff.mp hRE).2.mono_right inter_subset_left⟩
  have hEqE : (M ／ C ＼ D).E = N'.E := by
    change R = (A \ CA) \ ((A \ CA) \ R)
    ext x
    have hx : x ∈ R → x ∈ A \ CA := fun h => hRC h
    simp only [Set.mem_sdiff] at hx ⊢
    tauto
  have hEq : M ／ C ＼ D = N' := by
    apply matroid_eq_of_zRanks hEqE
    intro X hx
    have hxa := hx.trans hNA
    have hxC := hx.trans hRE
    have hxCA := hx.trans hRC
    have hxD' : X ⊆ ((M ↾ A) ／ CA).E \ D' := by
      change X ⊆ N'.E
      rwa [← hEqE]
    have hCeq : CA ∪ CB = C := by dsimp [CA,CB]; rw [← inter_union_distrib_left,hu,inter_eq_left.mpr hC]
    have h0 : zRank M ∅ = 0 := by simp [zRank]
    have add {U V : Set E} (hU : U ⊆ A) (hV : V ⊆ B) :=
      rank_split_additive h0 (zRank_submod M) hd (by rwa [hu]) hU hV
    have zc : zRank M C = zRank M CA + zRank M CB := by rw [← hCeq]; exact add hCA hCB
    have zxc : zRank M (X ∪ C) = zRank M (X ∪ CA) + zRank M CB := by
      have H := add (union_subset hxa hCA) hCB
      rwa [union_assoc,hCeq] at H
    have zca : zRank (M ↾ A) CA = zRank M CA := by
      unfold zRank
      rw [M.restrict_eRk_eq hCA]
    have zxca : zRank (M ↾ A) (X ∪ CA) = zRank M (X ∪ CA) := by
      unfold zRank
      rw [M.restrict_eRk_eq (union_subset hxa hCA)]
    have lhs := zRank_contract_add M hC hxC
    have rhs := zRank_contract_add (M ↾ A) hCA hxCA
    rw [zca,zxca] at rhs
    change zRank (M ／ C ＼ D) X = zRank ((M ↾ A) ／ CA ＼ D') X
    rw [zRank_delete_eq _ hx,zRank_delete_eq _ hxD']
    omega
  exact ⟨CA,D',hEq⟩

#print axioms minor_of_rankSplit_restrict

omit [Finite E] in
theorem minor_restrict_parent (M : Matroid E) {X : Set E} (hX : X ⊆ M.E) :
    M ↾ X ≤m M := by
  refine ⟨∅, M.E \ X, ?_⟩
  rw [contract_empty,delete_eq_restrict]
  congr 1
  tauto_set

theorem rankConnected_minor_switch_of_not_delete {M N : Matroid E} {e : E}
    (he : e ∈ M.E) (hM : RankIsConnected M) (hN : RankIsConnected N)
    (hNM : N ≤m M ＼ {e}) (hD : ¬RankIsConnected (M ＼ {e})) :
    RankIsConnected (M ／ {e}) ∧ N ≤m M ／ {e} := by
  unfold RankIsConnected RankConnected at hD
  push Not at hD
  obtain ⟨A,B,hAB⟩ := hD
  obtain ⟨hK,hA,hB⟩ := contract_rankConnected_and_restrict_of_delete_split M he hM hAB
  have haK : A ⊆ (M ／ {e}).E := by
    rw [contract_ground,← show A ∪ B = M.E \ {e} from hAB.2.2.2.1]
    exact subset_union_left
  have hbK : B ⊆ (M ／ {e}).E := by
    rw [contract_ground,← show A ∪ B = M.E \ {e} from hAB.2.2.2.1]
    exact subset_union_right
  refine ⟨hK,?_⟩
  rcases rankConnected_minor_one_side hNM hN hAB with hNA | hNB
  · have H := minor_of_rankSplit_restrict hNM hAB hNA
    rw [← hA] at H
    exact H.trans (minor_restrict_parent _ haK)
  · rcases hAB with ⟨h1,h2,h3,h4,h5⟩
    have H := minor_of_rankSplit_restrict hNM
      ⟨h2,h1,h3.symm,by rwa [union_comm],by rwa [add_comm]⟩ hNB
    rw [← hB] at H
    exact H.trans (minor_restrict_parent _ hbK)

omit [Finite E] in
theorem isMinor_dual_of_isMinor {M N : Matroid E} (hNM : N ≤m M) : N✶ ≤m M✶ := by
  obtain ⟨C,D,_,_,hd,rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  refine ⟨D,C,?_⟩
  rw [dual_contract_delete,contract_delete_comm _ hd.symm]

theorem rankConnected_minor_switch_of_not_contract {M N : Matroid E} {e : E}
    (he : e ∈ M.E) (hM : RankIsConnected M) (hN : RankIsConnected N)
    (hNM : N ≤m M ／ {e}) (hK : ¬RankIsConnected (M ／ {e})) :
    RankIsConnected (M ＼ {e}) ∧ N ≤m M ＼ {e} := by
  have h := isMinor_dual_of_isMinor hNM
  rw [dual_contract] at h
  have hK' : ¬RankIsConnected (M✶ ＼ {e}) := by rwa [← dual_contract,rankConnected_dual_iff]
  obtain ⟨H,h'⟩ := rankConnected_minor_switch_of_not_delete (M:=M✶)
    (by simpa only [dual_ground] using he) ((rankConnected_dual_iff _).mpr hM)
    ((rankConnected_dual_iff _).mpr hN) h hK'
  have hm' := isMinor_dual_of_isMinor h'
  rw [dual_contract_dual,dual_dual] at hm'
  rw [← dual_delete,rankConnected_dual_iff] at H
  exact ⟨H,hm'⟩

#print axioms rankConnected_minor_switch_of_not_delete
#print axioms rankConnected_minor_switch_of_not_contract

def SingletonStep (M P : Matroid E) : Prop :=
  ∃ e ∈ M.E, P = M ＼ {e} ∨ P = M ／ {e}

theorem rankConnected_minor_singleton_step {M N : Matroid E}
    (hNM : N ≤m M) (hneq : N ≠ M)
    (hM : RankIsConnected M) (hN : RankIsConnected N) :
    ∃ P, SingletonStep M P ∧ RankIsConnected P ∧ N ≤m P := by
  obtain ⟨C,D,hC,hD,_,heq⟩ := hNM.exists_eq_contract_delete_disjoint
  by_cases h : C.Nonempty
  · obtain ⟨e,he⟩ := h
    have hm : e ∈ M.E := hC he
    have hK : N ≤m M ／ {e} := by
      refine ⟨C \ {e},D,?_⟩
      rw [heq,contract_contract]
      congr 2
      ext x
      simp only [mem_union,mem_singleton_iff,mem_sdiff]
      have h' : x = e → x ∈ C := by rintro rfl; exact he
      tauto
    by_cases hkc : RankIsConnected (M ／ {e})
    · exact ⟨_,⟨e,hm,Or.inr rfl⟩,hkc,hK⟩
    · obtain ⟨hd,hND⟩ := rankConnected_minor_switch_of_not_contract hm hM hN hK hkc
      exact ⟨_,⟨e,hm,Or.inl rfl⟩,hd,hND⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h,contract_empty] at heq
    have hd : D.Nonempty := by
      by_contra! hde
      exact hneq (by simpa [hde] using heq)
    obtain ⟨e,he⟩ := hd
    have hm : e ∈ M.E := hD he
    have hD' : N ≤m M ＼ {e} := by
      refine ⟨∅,D \ {e},?_⟩
      rw [heq,contract_empty,delete_delete]
      congr 1
      ext x
      simp only [mem_union,mem_singleton_iff,mem_sdiff]
      have h' : x = e → x ∈ D := by rintro rfl; exact he
      tauto
    by_cases hdc : RankIsConnected (M ＼ {e})
    · exact ⟨_,⟨e,hm,Or.inl rfl⟩,hdc,hD'⟩
    · obtain ⟨hk,hNK⟩ := rankConnected_minor_switch_of_not_delete hm hM hN hD' hdc
      exact ⟨_,⟨e,hm,Or.inr rfl⟩,hk,hNK⟩

theorem singletonStep_ncard_lt {M P : Matroid E} (h : SingletonStep M P) :
    P.E.ncard < M.E.ncard := by
  obtain ⟨e,he,rfl | rfl⟩ := h <;>
    change (M.E \ {e}).ncard < M.E.ncard <;>
    exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne sdiff_subset (fun h =>
      (show e ∉ M.E \ {e} by simp) (h.symm ▸ he)))

theorem rankConnected_minor_chain {M N : Matroid E} (hNM : N ≤m M)
    (hM : RankIsConnected M) (hN : RankIsConnected N) :
    Relation.ReflTransGen (fun A B => SingletonStep A B ∧ RankIsConnected A ∧ RankIsConnected B) M N := by
  induction M using (measure (fun M : Matroid E => M.E.ncard)).wf.induction with
  | h M ih =>
    by_cases h : N = M
    · subst N
      exact Relation.ReflTransGen.refl
    obtain ⟨P,hP,hPc,hNP⟩ := rankConnected_minor_singleton_step hNM h hM hN
    exact (Relation.ReflTransGen.single ⟨hP,hM,hPc⟩).trans
      (ih P (singletonStep_ncard_lt hP) hNP hPc)

#print axioms rankConnected_minor_singleton_step
#print axioms rankConnected_minor_chain

theorem independent_of_zRank_eq_zCard {M : Matroid E} {X : Set E}
    (h : zRank M X = zCard X) : M.Indep X := by
  apply Matroid.indep_iff_eRk_eq_encard.mpr
  unfold zRank zCard at h
  have H : (M.eRk X).toNat = X.encard.toNat := by omega
  exact (ENat.natCast_toNat (finite_eRk _ _)).symm.trans
    ((congrArg (fun m : ℕ => (m:ℕ∞)) H).trans (ENat.natCast_toNat (finite_encard _)))

theorem rankSplit_no_crossing_circuit {M : Matroid E} {A B C : Set E}
    (h : RankSplit (zRank M) M.E A B) (hC : M.IsCircuit C) :
    C ⊆ A ∨ C ⊆ B := by
  rcases h with ⟨_,_,hd,hu,hr⟩
  have hcup : (C ∩ A) ∪ (C ∩ B) = C := by
    rw [← inter_union_distrib_left,hu,inter_eq_left.mpr hC.subset_ground]
  by_contra! hCross
  obtain ⟨hCA,hCB⟩ := hCross
  have hIA := hC.ssubset_indep (inter_subset_left.ssubset_of_ne (fun h => hCA (h ▸ inter_subset_right)))
  have hIB := hC.ssubset_indep (inter_subset_left.ssubset_of_ne (fun h => hCB (h ▸ inter_subset_right)))
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have hR := rank_split_additive h0 (zRank_submod M) hd
    (by rwa [hu]) (X := C ∩ A) (Y := C ∩ B) inter_subset_right inter_subset_right
  have hRA : zRank M (C ∩ A) = zCard (C ∩ A) := by simp [zRank,zCard,hIA.eRk_eq_encard]
  have hRB : zRank M (C ∩ B) = zCard (C ∩ B) := by simp [zRank,zCard,hIB.eRk_eq_encard]
  have hCard := zCard_union (hd.mono (inter_subset_right : C ∩ A ⊆ A)
    (inter_subset_right : C ∩ B ⊆ B))
  rw [hcup] at hR hCard
  exact hC.not_indep (independent_of_zRank_eq_zCard
    (hR.trans ((congrArg₂ (· + ·) hRA hRB).trans hCard.symm)))

omit [Finite E] in
theorem zRank_eq_zCard_of_basis {M : Matroid E} {I X : Set E}
    (hI : M.IsBasis I X) : zRank M X = zCard I := by
  simp [zRank,zCard,hI.eRk_eq_encard]

theorem rankSplit_of_no_crossing_circuit {M : Matroid E} {A B : Set E}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = M.E)
    (hc : ∀ C, M.IsCircuit C → C ⊆ A ∨ C ⊆ B) : RankSplit (zRank M) M.E A B := by
  have hAG : A ⊆ M.E := by rw [← hu]; exact subset_union_left
  have hBG : B ⊆ M.E := by rw [← hu]; exact subset_union_right
  obtain ⟨I,hI⟩ := M.exists_isBasis A hAG
  obtain ⟨J,hJ⟩ := M.exists_isBasis B hBG
  have hjG : I ∪ J ⊆ M.E := union_subset hI.indep.subset_ground hJ.indep.subset_ground
  have hind : M.Indep (I ∪ J) := by
    apply (indep_iff_forall_subset_not_isCircuit hjG).mpr
    intro C hC hCi
    rcases hc C hCi with hCA | hCB
    · have hCI : C ⊆ I := by
        intro x hx
        have hxd : x ∈ I ∨ x ∈ J := hC hx
        exact hxd.resolve_right (fun hxJ => disjoint_left.mp hd (hCA hx) (hJ.subset hxJ))
      exact hCi.not_indep (hI.indep.subset hCI)
    · have hCJ : C ⊆ J := by
        intro x hx
        have hxd : x ∈ I ∨ x ∈ J := hC hx
        exact hxd.resolve_left (fun hxI => disjoint_left.mp hd (hI.subset hxI) (hCB hx))
      exact hCi.not_indep (hJ.indep.subset hCJ)
  have hlo := zRank_mono M hjG
  have hI' := zRank_eq_zCard_of_basis hI
  have hJ' := zRank_eq_zCard_of_basis hJ
  have hU := zRank_eq_zCard_of_basis hind.isBasis_self
  have hC := zCard_union (hd.mono hI.subset hJ.subset)
  have h0 : zRank M ∅ = 0 := by simp [zRank]
  have hup := zRank_submod M A B
  rw [disjoint_iff_inter_eq_empty.mp hd,hu,h0] at hup
  exact ⟨hA,hB,hd,hu,by omega⟩

theorem rankConnected_iff_crossing_circuits (M : Matroid E) :
    RankIsConnected M ↔
      ∀ A B : Set E, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = M.E →
        ∃ C, M.IsCircuit C ∧ ¬ C ⊆ A ∧ ¬ C ⊆ B := by
  constructor
  · intro h A B hA hB hd hu
    by_contra! hC
    apply h A B
    exact rankSplit_of_no_crossing_circuit hA hB hd hu (fun C h => or_iff_not_imp_left.mpr (hC C h))
  · intro h A B hs
    obtain ⟨C,hC,hCA,hCB⟩ := h A B hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    exact (rankSplit_no_crossing_circuit hs hC).elim hCA hCB

#print axioms rankConnected_iff_crossing_circuits

/-- The two-elimination proof of circuit transitivity. See Oxley,
    Matroid Theory, 2nd ed., Proposition 4.1.2. -/
theorem circuit_join {M : Matroid E} {C₁ C₂ : Set E} {x y : E}
    (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂)
    (hx : x ∈ C₁) (hy : y ∈ C₂) (hi : (C₁ ∩ C₂).Nonempty) :
    ∃ C, M.IsCircuit C ∧ x ∈ C ∧ y ∈ C := by
  induction hn : (C₁ ∪ C₂).ncard using Nat.strong_induction_on generalizing C₂ with
  | h n ih =>
    by_cases hxy : x ∈ C₂
    · exact ⟨C₂,h₂,hxy,hy⟩
    by_cases hyx : y ∈ C₁
    · exact ⟨C₁,h₁,hx,hyx⟩
    obtain ⟨z,hz₁,hz₂⟩ := hi
    obtain ⟨C₃,hs₃,h₃,hx₃⟩ := h₁.strong_elimination h₂ hz₁ hz₂ hx hxy
    by_cases hy₃ : y ∈ C₃
    · exact ⟨C₃,h₃,hx₃,hy₃⟩
    have hc₃₁ : ¬ C₃ ⊆ C₁ := by
      intro h
      have hh := h₁.eq_of_dep_subset h₃.dep h
      exact (hs₃ (hh.symm ▸ hz₁)).2 rfl
    obtain ⟨w,hw₃,hw₁⟩ := Set.not_subset.mp hc₃₁
    have hw₂ : w ∈ C₂ := ((hs₃ hw₃).1).resolve_left hw₁
    obtain ⟨C₄,hs₄,h₄,hy₄⟩ := h₂.strong_elimination h₃ hw₂ hw₃ hy hy₃
    have hc₄₂ : ¬ C₄ ⊆ C₂ := by
      intro h
      have hh := h₂.eq_of_dep_subset h₄.dep h
      exact (hs₄ (hh.symm ▸ hw₂)).2 rfl
    obtain ⟨v,hv₄,hv₂⟩ := Set.not_subset.mp hc₄₂
    have hv₃ : v ∈ C₃ := ((hs₄ hv₄).1).resolve_left hv₂
    have hv₁ : v ∈ C₁ := ((hs₃ hv₃).1).resolve_right hv₂
    have h41 : C₄ ⊆ C₁ ∪ C₂ := by
      intro u hu
      exact ((hs₄ hu).1).elim Or.inr (fun h => (hs₃ h).1)
    have hLt : (C₁ ∪ C₄).ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard (ht := Set.finite_univ.subset (Set.subset_univ _))
      refine (union_subset subset_union_left h41).ssubset_of_ne ?_
      intro h
      have hW : w ∈ C₁ ∪ C₄ := h.symm ▸ Set.mem_union_right C₁ hw₂
      exact (hs₄ (hW.resolve_left hw₁)).2 rfl
    exact ih _ hLt h₄ hy₄ ⟨v,hv₁,hv₄⟩ rfl

theorem rankConnected_pair_circuit_iff (M : Matroid E) :
    RankIsConnected M ↔
      ∀ a ∈ M.E, ∀ b ∈ M.E, a ≠ b → ∃ C, M.IsCircuit C ∧ a ∈ C ∧ b ∈ C := by
  rw [rankConnected_iff_crossing_circuits]
  constructor
  · intro h a ha b hb hab
    let A : Set E := {x | x ∈ M.E ∧ (a = x ∨ ∃ C, M.IsCircuit C ∧ a ∈ C ∧ x ∈ C)}
    by_contra hb'
    have hAA : a ∈ A := ⟨ha,Or.inl rfl⟩
    have hBA : b ∉ A := by intro hh; exact hh.2.elim hab hb'
    obtain ⟨C,hC,hCA,hCB⟩ := h A (M.E \ A) ⟨a,hAA⟩ ⟨b,hb,hBA⟩
      disjoint_sdiff_right (union_sdiff_cancel (fun _ hx => hx.1))
    have hca : C ∩ A ≠ ∅ := by
      intro hn
      apply hCB
      refine subset_sdiff.mpr ⟨hC.subset_ground, disjoint_iff_inter_eq_empty.mpr hn⟩
    obtain ⟨v,hvC,hvA⟩ := Set.nonempty_iff_ne_empty.mpr hca
    obtain ⟨w,hwC,hwA⟩ := Set.not_subset.mp hCA
    apply hwA
    refine ⟨hC.subset_ground hwC,Or.inr ?_⟩
    rcases hvA.2 with hv | ⟨B,hB,haB,hvB⟩
    · subst v
      exact ⟨C,hC,hvC,hwC⟩
    · exact circuit_join hB hC haB hwC ⟨v,hvB,hvC⟩
  · intro h A B hA hB hd hu
    obtain ⟨a,ha⟩ := hA
    obtain ⟨b,hb⟩ := hB
    have hAG : A ⊆ M.E := by rw [← hu]; exact subset_union_left
    have hBG : B ⊆ M.E := by rw [← hu]; exact subset_union_right
    have hab : a ≠ b := fun he => disjoint_left.mp hd (he ▸ ha) hb
    obtain ⟨C,hC,haC,hbC⟩ := h a (hAG ha) b (hBG hb) hab
    exact ⟨C,hC,fun h => disjoint_left.mp hd (h hbC) hb,
      fun h => disjoint_left.mp hd ha (h haC)⟩

#print axioms circuit_join
#print axioms rankConnected_pair_circuit_iff
end Matroid
end KiwiLean.Speyer.Structure
