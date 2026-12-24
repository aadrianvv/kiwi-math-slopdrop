module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverDisjointContract

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem receiver_subtype_contraction_rank (M : Matroid E) {L H : Set E}
    (hLH : L⊆H) (hH : H⊆M.E) (X : Set H) (hX : X⊆(Subtype.val ⁻¹' L)ᶜ) :
    zRank ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L)) X =
      zRank (M ／ L) (Subtype.val '' X) := by
  let N := M.comap (Subtype.val : H→E)
  let F : Set H := Subtype.val ⁻¹' L
  have g : N.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>hH i.property)
  have fL : Subtype.val '' F=L := image_preimage_eq_of_subset (by simpa using hLH)
  have hD : X⊆N.E\F := by rwa [g,←compl_eq_univ_sdiff]
  have Hr := zRank_contract_add N (g ▸ subset_univ F) hD
  have imageSub : Subtype.val '' X⊆M.E\L := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hH i.property, hX hi⟩
  have K := zRank_contract_add M (hLH.trans hH) imageSub
  have rk (U : Set H) : zRank N U=zRank M (Subtype.val '' U) := by simp [N,zRank]
  rw [rk,rk,Set.image_union,fL] at Hr
  exact add_right_cancel (Hr.trans K.symm)

theorem sender_receiver_pure_strict (M : Matroid E) (hm : CircuitConnected M)
    {L H : Set E} (hL : L.Nonempty) (hH : H⊆M.E) (hf : FullLoss M (M.E\H) H L)
    (X : Set H) (hne : X.Nonempty)
    (hs : alwaysSaturated ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L)) X) :
    zRank ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L)) X <
      zRank (M.comap (Subtype.val : H→E)) X := by
  let N := M.comap (Subtype.val : H→E)
  let F : Set H := Subtype.val ⁻¹' L
  let Q := M ／ L
  let B := M.E\H
  let D := H\L
  let W : Set E := Subtype.val '' X
  have g : N.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>hH i.property)
  have fD : Subtype.val '' (N.E\F)=D := by
    rw [g,←compl_eq_univ_sdiff]
    change Subtype.val '' (Subtype.val ⁻¹' L)ᶜ=H\L
    ext x; simp [mem_sdiff,and_comm]
  have fX : W⊆D := fD ▸ image_mono hs.1
  have e : Subtype.val '' ((N.E\F)\X)=D\W := by
    rw [Set.image_sdiff Subtype.val_injective,fD]
  have K : zRank (N ／ F) X+zRank (N ／ F) ((N.E\F)\X)=zRank (N ／ F) (N.E\F) := by
    by_cases h : ((N ／ F).E\X).Nonempty
    · have r (U : Set H) (hU : (N ／ F).IsBase U) := (zRank_eq_zCard_of_basis (hs.2 U hU)).symm
      have E' := (rankSplit_of_constant_base_inter (N ／ F) hs.1 hne h r).2.2.2.2
      simpa only [contract_ground] using E'
    · have h' : (N ／ F).E=X := (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)).antisymm hs.1
      simp only [contract_ground] at h'
      simp [h',zRank]
  have sub (U : Set H) (hU : U⊆N.E\F) :
      zRank (N ／ F) U=zRank Q (Subtype.val '' U) := by
    apply receiver_subtype_contraction_rank M hf.1 hH U
    rwa [g,←compl_eq_univ_sdiff] at hU
  rw [sub X hs.1,sub _ sdiff_subset,sub _ Subset.rfl,e,fD] at K
  change zRank Q W+zRank Q (D\W)=zRank Q D at K
  have eqU : D∪B=Q.E := by
    change (H\L)∪(M.E\H)=(M.E\L)
    ext i
    have t := @hf.1 i; have k := @hH i
    simp only [mem_sdiff,mem_union]; tauto
  have R := fullLoss_complement_rank_add M hf disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH])
  change zRank Q D+zRank Q B=zRank Q Q.E at R
  have E' := rank_split_additive (by simp [zRank]) (zRank_submod Q)
    ((disjoint_sdiff_right : Disjoint H B).mono_left sdiff_subset) (eqU.symm ▸ R)
    (X:=D\W) (Y:=B) sdiff_subset Subset.rfl
  have E'' : (D\W)∪B=Q.E\W := by
    rw [←eqU]
    ext i; have t := @fX i; have d := (Set.disjoint_left.mp (disjoint_sdiff_right : Disjoint H B)) (a:=i)
    simp only [D,mem_sdiff,mem_union] at t ⊢
    tauto
  rw [E''] at E'
  have cp : zRank Q W+zRank Q (Q.E\W)=zRank Q Q.E := by omega
  have ws : W⊆M.E\L := fX.trans (sdiff_subset_sdiff_left hH)
  have K' := receiver_pure_exterior_rank_strict M hm (hf.1.trans hH) hL ws (hne.image _) cp
  change zRank (N ／ F) X<zRank N X
  rw [sub X hs.1]
  simpa only [Q,N,W,zRank,eRk_comap] using K'

#print axioms sender_receiver_pure_strict
end KiwiLean.Speyer.Structure.Penultimate
