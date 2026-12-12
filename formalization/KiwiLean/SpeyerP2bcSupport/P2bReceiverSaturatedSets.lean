module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverRanks

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

def alwaysSaturated (M : Matroid E) (D : Set E) : Prop :=
  D⊆M.E ∧ ∀ B,M.IsBase B → M.IsBasis (B∩D) D

theorem alwaysSaturated_of_const (M : Matroid E) {D : Set E} (hD : D⊆M.E)
    {c : ℤ} (h : ∀ B,M.IsBase B → zCard (B∩D)=c) : alwaysSaturated M D := by
  refine ⟨hD,fun B hB=>?_⟩
  apply basis_of_indep_card_eq (hB.indep.inter_right _) inter_subset_right hD
  rw [h B hB,zRank_of_constant_base_inter M hD h]

theorem alwaysSaturated_empty (M : Matroid E) : alwaysSaturated M ∅ :=
  alwaysSaturated_of_const M (empty_subset _) (c:=0) (by intro B hB; simp [zCard])

omit [Finite E] in
theorem alwaysSaturated_full (M : Matroid E) : alwaysSaturated M M.E :=
  ⟨Subset.rfl,fun B hB=>by simpa only [inter_eq_left.mpr hB.subset_ground] using hB.isBasis_ground⟩

theorem alwaysSaturated_inter_union (M : Matroid E) {A D : Set E}
    (hA : alwaysSaturated M A) (hD : alwaysSaturated M D) :
    alwaysSaturated M (A∩D) ∧ alwaysSaturated M (A∪D) ∧
      zRank M A+zRank M D=zRank M (A∩D)+zRank M (A∪D) := by
  let c (B F : Set E) := zCard (B∩F)
  have eql (B : Set E) (hB : M.IsBase B) :
      c B A+c B D=c B (A∩D)+c B (A∪D) := by
    have H := ncard_union_add_ncard_inter (B∩A) (B∩D)
    rw [←inter_union_distrib_left,show (B∩A)∩(B∩D)=B∩(A∩D) by ext x; simp only [mem_inter_iff];tauto] at H
    simp only [c,zCard_ncard]
    exact_mod_cast H.symm.trans (add_comm _ _)
  have defA (B : Set E) (hB : M.IsBase B) : c B A=zRank M A :=
    (zRank_eq_zCard_of_basis (hA.2 B hB)).symm
  have defD (B : Set E) (hB : M.IsBase B) : c B D=zRank M D :=
    (zRank_eq_zCard_of_basis (hD.2 B hB)).symm
  have bound (B : Set E) (hB : M.IsBase B) (X : Set E) : c B X≤zRank M X := by
    have H := zRank_mono M (inter_subset_right : B∩X⊆X)
    rwa [zRank_eq_zCard_of_basis (hB.indep.inter_right X).isBasis_self] at H
  have H := zRank_submod M A D
  change zRank M (A∩D)+zRank M (A∪D)≤zRank M A+zRank M D at H
  have I (B : Set E) (hB : M.IsBase B) :
      c B (A∩D)=zRank M (A∩D) ∧ c B (A∪D)=zRank M (A∪D) := by
    have K := eql B hB
    rw [defA B hB,defD B hB] at K
    have L := bound B hB (A∩D)
    have R := bound B hB (A∪D)
    omega
  obtain ⟨B,hB⟩ := M.exists_isBase
  have K := eql B hB
  rw [defA B hB,defD B hB,(I B hB).1,(I B hB).2] at K
  exact ⟨alwaysSaturated_of_const M (inter_subset_left.trans hA.1) (fun B hB=>(I B hB).1),
    alwaysSaturated_of_const M (union_subset hA.1 hD.1) (fun B hB=>(I B hB).2),K⟩

theorem alwaysSaturated_compl (M : Matroid E) {D : Set E} (hD : alwaysSaturated M D) :
    alwaysSaturated M (M.E\D) := by
  apply alwaysSaturated_of_const M sdiff_subset (c:=zRank M M.E-zRank M D)
  intro B hB
  have hd : Disjoint (B∩D) (B∩(M.E\D)) :=
    (disjoint_sdiff_right : Disjoint D (M.E\D)).mono inter_subset_right inter_subset_right
  have e : (B∩D)∪(B∩(M.E\D))=B := by
    rw [←inter_union_distrib_left,union_comm D (M.E\D),sdiff_union_of_subset hD.1,
      inter_eq_left.mpr hB.subset_ground]
  have H := zCard_union hd
  rw [e,←zRank_eq_zCard_of_basis (hD.2 B hB),←zRank_eq_zCard_of_basis hB.isBasis_ground] at H
  omega

theorem alwaysSaturated_sdiff (M : Matroid E) {D W : Set E}
    (hD : alwaysSaturated M D) (hW : alwaysSaturated M W) :
    alwaysSaturated M (W\D) := by
  have H := (alwaysSaturated_inter_union M hW (alwaysSaturated_compl M hD)).1
  have e : W∩(M.E\D)=W\D := by
    ext x; simp only [mem_inter_iff,mem_sdiff]
    have K := @hW.1 x
    tauto
  rwa [e] at H

#print axioms alwaysSaturated_sdiff
end KiwiLean.Speyer.Structure.Penultimate
