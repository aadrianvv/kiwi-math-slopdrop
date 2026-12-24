module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSaturatedSets

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

def receiverAppendable (N R : Matroid E) (C : Set E→Prop) (y : Option E→ℝ) (W : Set E) : Prop :=
  W⊆N.E ∧ alwaysSaturated R W ∧ N.E\W∈oldActiveLabels N C y ∧
    N ／ (N.E\W)=R ↾ W

theorem alwaysSaturated_disjoint_add (R : Matroid E) {X Y : Set E}
    (hX : alwaysSaturated R X) (hY : alwaysSaturated R Y) (hd : Disjoint X Y) :
    zRank R (X∪Y)=zRank R X+zRank R Y := by
  have K := (alwaysSaturated_inter_union R hX hY).2.2
  rw [Set.disjoint_iff_inter_eq_empty.mp hd] at K
  simpa [zRank,add_comm] using K.symm

theorem alwaysSaturated_contract_restrict (R : Matroid E) {D W : Set E}
    (hD : alwaysSaturated R D) (hW : alwaysSaturated R W) (hDW : D⊆W) :
    (R ↾ W) ／ (W\D)=R ↾ D := by
  let S := R ↾ W
  have g : S.E=W := restrict_ground_eq
  have N : (S ／ (W\D)).E=D := by
    rw [contract_ground,g]
    exact sdiff_sdiff_cancel_left hDW
  have dualS := alwaysSaturated_sdiff R hD hW
  have hd : Disjoint D (W\D) := disjoint_sdiff_right
  have rank := alwaysSaturated_disjoint_add R hD dualS hd
  rw [union_comm,sdiff_union_of_subset hDW] at rank
  have dset : D⊆S.E\(W\D) := by
    rw [g,sdiff_sdiff_cancel_left hDW]
  have C := zRank_contract_add S (g ▸ (sdiff_subset : W\D⊆W)) dset
  rw [union_comm,sdiff_union_of_subset hDW] at C
  have eq (X : Set E) (hx : X⊆W) : zRank S X=zRank R X := by
    unfold S zRank
    rw [restrict_eRk_eq _ hx]
  rw [eq W Subset.rfl,eq _ sdiff_subset] at C
  have eqD := eq _ hDW
  have same : zRank S D=zRank (S ／ (W\D)) D := by omega
  have HH := rankPreserving_contract_restr_eq S (g ▸ (sdiff_subset : W\D⊆W)) dset same
  have H' : (S ／ (W\D)) ↾ D=S ／ (W\D) :=
    (congrArg (fun G=> (S ／ (W\D)) ↾ G) N.symm).trans (restrict_ground_eq_self _)
  rw [H',show S ↾ D=R ↾ D from restrict_restrict_eq R hDW] at HH
  exact HH

theorem receiverAppendable_down (N R : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (y : Option E→ℝ)
    (hmass : ∀ X,alwaysSaturated R X→subsetMass (fun i=>y (some i)) X=zRank R X)
    {W D : Set E} (hW : receiverAppendable N R C y W)
    (hD : alwaysSaturated R D) (hDW : D⊆W) :
    receiverAppendable N R C y D := by
  rcases hW with ⟨wN,sw,act,eq⟩
  let L := N.E\W
  let L' := N.E\D
  let K := W\D
  have hK : alwaysSaturated R K := alwaysSaturated_sdiff R hD sw
  have lk : K∪L=L' := by
    ext x
    have H := @hDW x
    have H' := @wN x
    simp only [K,L,L',mem_sdiff,mem_union] at *
    tauto
  have le : L⊆L' := sdiff_subset_sdiff_right hDW
  have hK₀ : K⊆N.E\L := by
    intro x hx
    exact ⟨wN hx.1,fun h=>h.2 hx.1⟩
  have Hr := zRank_contract_add N (sdiff_subset : L⊆N.E) hK₀
  have kk : zRank (N ／ L) K=zRank R K := by
    rw [eq]
    unfold zRank
    rw [restrict_eRk_eq _ sdiff_subset]
  rw [lk,kk] at Hr
  have m := subsetMass_modular (fun i=>y (some i)) K L
  have d : Disjoint K L := by
    apply disjoint_left.mpr
    exact fun i hi h=>h.2 hi.1
  rw [Set.disjoint_iff_inter_eq_empty.mp d,lk,show subsetMass (fun i=>y (some i)) ∅=0 by simp [subsetMass],zero_add,
    hmass K hK] at m
  have eqCap :
      capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) L'=
      capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) L := by
    unfold capValue
    have hr : (zRank N L' : ℝ)=(zRank R K : ℝ)+zRank N L := by exact_mod_cast Hr.symm
    linarith
  refine ⟨hDW.trans wN,hD,⟨cut.up le act.1,fun G hG=>?_⟩,?_⟩
  · rw [show N.E\D=L' from rfl,eqCap]
    exact act.2 G hG
  · change N ／ L'=R ↾ D
    rw [←lk,union_comm,←contract_contract,eq]
    exact alwaysSaturated_contract_restrict R hD sw hDW

#print axioms receiverAppendable_down
end KiwiLean.Speyer.Structure.Penultimate
