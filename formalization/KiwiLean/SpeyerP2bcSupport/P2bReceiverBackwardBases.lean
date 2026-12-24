module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardCell

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem saturated_card_modular_split (S : Matroid E) {F G B : Set E}
    (hF : F⊆S.E) (hG : G⊆S.E)
    (mod : zRank S F+zRank S G=zRank S (F∩G)+zRank S (F∪G))
    (hB : S.IsBase B) (hSat : S.IsBasis (B∩F) F) :
    S.IsBasis (B∩G) G ↔
      (S ↾ F).IsBasis ((B∩F)∩(F∩G)) (F∩G) ∧
        (S ／ F).IsBasis ((B\F)∩(G\F)) (G\F) := by
  let X := F∩G
  let Y := G\F
  let A := (B∩F)∩X
  let D := (B\F)∩Y
  let L := S ↾ F
  let R := S ／ F
  have rL : zRank L X=zRank S X := by
    change zRank (S ↾ F) X = _
    have H : (S ↾ F).eRk X=S.eRk X := S.restrict_eRk_eq (inter_subset_left : X⊆F)
    rw [zRank,zRank,H]
  have yg : Y⊆R.E := by
    change Y⊆(S ／ F).E
    rw [contract_ground]
    exact sdiff_subset_sdiff_left hG
  have fx : X⊆L.E := inter_subset_left
  have g : Y∪F=F∪G := by
    ext x; simp only [Y,mem_union,mem_sdiff]; tauto
  have rk := zRank_contract_add S hF (show Y⊆S.E\F from sdiff_subset_sdiff_left hG)
  rw [g] at rk
  have sumRank : zRank S G=zRank L X+zRank R Y := by
    rw [rL]
    change zRank R Y+zRank S F=zRank S (F∪G) at rk
    change zRank S F+zRank S G=zRank S X+zRank S (F∪G) at mod
    omega
  have xd : Disjoint A D := by
    refine (disjoint_sdiff_right : Disjoint F (S.E\F)).mono ?_ ?_
    · exact (inter_subset_left : A⊆B∩F).trans inter_subset_right
    · exact (inter_subset_right : D⊆Y).trans (sdiff_subset_sdiff_left hG)
  have e : A∪D=B∩G := by ext x; simp only [A,D,X,Y,mem_union,mem_inter_iff,mem_sdiff]; tauto
  have sumCard := zCard_union xd
  rw [e] at sumCard
  have Lb : L.IsBase (B∩F) ∧ R.IsBase (B\F) :=
    (saturated_base_iff_minor_pair S hF).mp ⟨hB,hSat⟩
  have iA : L.Indep A := Lb.1.indep.inter_right X
  have iD : R.Indep D := Lb.2.indep.inter_right Y
  have lb := indep_card_le_rank iA (inter_subset_right : A⊆X)
  have db := indep_card_le_rank iD (inter_subset_right : D⊆Y)
  constructor
  · intro H
    have rr : zCard (B∩G)=zRank S G := (zRank_eq_zCard_of_basis H).symm
    have eA : zCard A=zRank L X := by omega
    have eD : zCard D=zRank R Y := by omega
    exact ⟨basis_of_indep_card_eq iA inter_subset_right fx eA,
      basis_of_indep_card_eq iD inter_subset_right yg eD⟩
  · intro H
    have l : zRank L X=zCard A := zRank_eq_zCard_of_basis H.1
    have r : zRank R Y=zCard D := zRank_eq_zCard_of_basis H.2
    exact basis_of_indep_card_eq (hB.indep.inter_right _) inter_subset_right hG (by omega)

theorem recover_active_sender_bases {J : Type*} (S L Q : Matroid E) (F : Set E)
    (hF : F⊆S.E) (C : J→Set E) (hC : ∀ i,C i⊆S.E)
    (mod : ∀ i,zRank S F+zRank S (C i)=zRank S (F∩C i)+zRank S (F∪C i))
    (hL : L.E=F) (d : Disjoint L.E (S ／ F).E)
    (hq : Q=L.disjointSum (S ／ F) d)
    (hB : ∀ B,Q.IsBase B ↔ S.IsBase B ∧ S.IsBasis (B∩F) F ∧
        ∀ i,S.IsBasis (B∩C i) (C i)) :
    ∀ A,L.IsBase A ↔ (S ↾ F).IsBase A ∧ ∀ i,(S ↾ F).IsBasis (A∩(F∩C i)) (F∩C i) := by
  let R := S ／ F
  have E' (A Y : Set E) (hA : A⊆F) (hY : Y⊆R.E) :
      (A∪Y)∩F=A ∧ (A∪Y)\F=Y := by
    have H : Y⊆S.E\F := hY
    constructor <;> ext x <;> have a := @hA x <;> have b := @H x <;>
      simp only [mem_union,mem_inter_iff,mem_sdiff] at * <;> tauto
  have H (A Y : Set E) (ha : L.IsBase A) (hy : R.IsBase Y) :
      (∀ i,(S ↾ F).IsBasis (A∩(F∩C i)) (F∩C i)) ∧
      ∀ i,R.IsBasis (Y∩(C i\F)) (C i\F) := by
    have U : Q.IsBase (A∪Y) := hq.symm ▸ base_disjointSum_union_explicit L R d ha hy
    have K := (hB _).mp U
    have eq := E' A Y (hL ▸ ha.subset_ground) hy.subset_ground
    have H' (i : J) := (saturated_card_modular_split S hF (hC i) (mod i) K.1 K.2.1).mp (K.2.2 i)
    simp only [eq.1,eq.2] at H'
    exact ⟨fun i=>(H' i).1,fun i=>(H' i).2⟩
  obtain ⟨Y,hy⟩ := R.exists_isBase
  intro A
  constructor
  · intro ha
    have U : Q.IsBase (A∪Y) := hq.symm ▸ base_disjointSum_union_explicit L R d ha hy
    have K := (hB _).mp U
    have e := (E' A Y (hL ▸ ha.subset_ground) hy.subset_ground).1
    exact ⟨e ▸ ((saturated_base_iff_minor_pair S hF).mp ⟨K.1,K.2.1⟩).1,(H A Y ha hy).1⟩
  · rintro ⟨ha,hC'⟩
    obtain ⟨A₀,h₀⟩ := L.exists_isBase
    have H' := (H A₀ Y h₀ hy).2
    have ag : A⊆F := (restrict_ground_eq (M:=S) (R:=F)) ▸ ha.subset_ground
    have e := E' A Y ag hy.subset_ground
    have K := (saturated_base_iff_minor_pair S (U:=A∪Y) hF).mpr
      ⟨e.1.symm ▸ ha,e.2.symm ▸ hy⟩
    have U : Q.IsBase (A∪Y) := (hB _).mpr ⟨K.1,K.2,fun i=>?_⟩
    · have V := U
      rw [hq,disjointSum_isBase_iff,hL,e.1] at V
      exact V.1
    · apply (saturated_card_modular_split S hF (hC i) (mod i) K.1 K.2).mpr
      rw [e.1,e.2]
      exact ⟨hC' i,H' i⟩

#print axioms saturated_card_modular_split
#print axioms recover_active_sender_bases
end KiwiLean.Speyer.Structure.Penultimate
