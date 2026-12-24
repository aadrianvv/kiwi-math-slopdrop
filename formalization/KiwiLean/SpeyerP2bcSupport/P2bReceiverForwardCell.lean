module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverLiftFace
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverEligibility

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem lift_marked_receiver_closed_cell (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (F : {G : Set E // C G}) (A : Set {G : Set E // C G})
    (hAF : ∀ G∈A,G.val⊆F.val)
    (L : Matroid (Option E)) (hL : L.E=markedOldSet F.val)
    (hB : ∀ B, L.IsBase B ↔ ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBase B ∧
      ∀ G∈A, ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBasis
        (B∩markedOldSet G.val) (markedOldSet G.val)) :
    let S := capMarkMatroid N C cut
    let R := S ／ markedOldSet F.val
    let d : Disjoint L.E R.E := by rw [hL,contract_ground]; exact disjoint_sdiff_right
    matroidBasePolytope (L.disjointSum R d) =
      closedActiveFace (matroidBasePolytope (freeMarked N))
        (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val)
        (insert ⟨univ,hAll⟩ (insert F A)) := by
  intro S R d
  let Q := L.disjointSum R d
  have g : Q.E=univ := by rw [disjointSum_ground_eq,hL,contract_ground,
    capMarkMatroid_ground,union_comm,sdiff_union_of_subset (subset_univ _)]
  let J := A
  let w (G : J) := markedOldSet G.val.val
  have sub (G : J) : w G⊆markedOldSet F.val :=
    insert_subset_insert (image_mono (hAF G.val G.property))
  have lift := lift_active_minor_bases S L (markedOldSet F.val)
    (capMarkMatroid_ground N C cut ▸ subset_univ _) w sub hL (by
      intro X
      refine (hB X).trans ?_
      constructor
      · intro H
        exact ⟨H.1,fun j=>H.2 j.val j.property⟩
      · intro H
        exact ⟨H.1,fun j hj=>H.2 ⟨j,hj⟩⟩)
  apply lift_marked_active_closed_face N C cut hAll _ (mem_insert _ _) Q g
  intro B
  rw [lift B]
  simp only [mem_insert_iff,or_imp,forall_and,forall_eq]
  have hX : markedOldSet (univ : Set E)=S.E := by
    rw [capMarkMatroid_ground]
    ext i; cases i <;> simp [markedOldSet]
  constructor
  · intro H
    exact ⟨H.1,hX.symm ▸ ((inter_eq_left.mpr H.1.subset_ground).symm ▸ H.1.isBasis_ground),
      H.2.1,fun G hG=>H.2.2 ⟨G,hG⟩⟩
  · intro H
    exact ⟨H.1,H.2.2.1,fun G=>H.2.2.2 G.val G.property⟩

#print axioms lift_marked_receiver_closed_cell
end KiwiLean.Speyer.Structure.Penultimate
