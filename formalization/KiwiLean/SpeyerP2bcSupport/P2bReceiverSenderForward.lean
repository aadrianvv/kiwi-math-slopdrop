module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverRelabelTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem mark_subtype_image_univ (F : Set E) :
    (Subtype.val '' (univ : Set F) : Set E)=F := by ext i; simp

theorem sender_lift_exact_closed_cell (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (F : {G : Set E // C G})
    (P : Matroid (Option F.val)) (pg : P.E=univ)
    (A : Set {X : Set F.val // C (Subtype.val '' X)})
    (hA : (⟨univ,(mark_subtype_image_univ F.val).symm ▸ F.property⟩ :
      {X : Set F.val // C (Subtype.val '' X)})∈A)
    (hp : matroidBasePolytope P=closedActiveFace
      (matroidBasePolytope (freeMarked (N.comap (Subtype.val : F.val→E))))
      (fun X : {X : Set F.val // C (Subtype.val '' X)} =>
        freeMarkedHyperCut (N.comap (Subtype.val : F.val→E)) X.val) A) :
    let f : Option F.val ↪ Option E := ⟨markSubtypeMap F.val,markSubtypeMap_injective F.val⟩
    let L := P.mapEmbedding f
    let S := capMarkMatroid N C cut
    let R := S ／ markedOldSet F.val
    let Lg : L.E=markedOldSet F.val := by
      change f '' P.E=_
      rw [pg,image_univ]
      exact markSubtypeMap_range F.val
    let d : Disjoint L.E R.E := by rw [Lg,contract_ground]; exact disjoint_sdiff_right
    matroidBasePolytope (L.disjointSum R d)=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val)
      (insert ⟨univ,hAll⟩ (insert F ((fun X=>⟨Subtype.val '' X.val,X.property⟩) '' A))) := by
  intro f L S R Lg d
  let G (X : {X : Set F.val // C (Subtype.val '' X)}) : {G : Set E // C G} :=
    ⟨Subtype.val '' X.val,X.property⟩
  let NA := N.comap (Subtype.val : F.val→E)
  let CA (X : Set F.val) : Prop := C (Subtype.val '' X)
  let cutA := cutOnSubtype_modular N C cut F.val
  have hAllA : CA univ := by change C (Subtype.val '' (univ : Set F.val)); rw [mark_subtype_image_univ]; exact F.property
  have KB := marked_chartLift_basis N C cut P pg A
    (marked_zero_cell_base_iff NA CA cutA hAllA A hA P hp)
  have sub : ∀ j∈G '' A,j.val⊆F.val := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := hj
    rintro e ⟨x,_,rfl⟩
    exact x.property
  refine lift_marked_receiver_closed_cell N C cut hAll F (G '' A) sub L Lg (fun B=>?_ )
  refine (KB.2 B).trans ?_
  apply and_congr_right
  intro _
  constructor
  · rintro H _ ⟨X,hX,rfl⟩
    exact H X hX
  · exact fun H X hX=>H (G X) (mem_image_of_mem G hX)

#print axioms sender_lift_exact_closed_cell
end KiwiLean.Speyer.Structure.Penultimate
