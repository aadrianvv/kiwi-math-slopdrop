module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMarkedAppendable

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem sender_liftMatroid_contract_mark (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) {F : Set E} (hF : C F)
    (P : Matroid (Option F)) (pg : P.E=univ) :
    (senderLiftMatroid N P pg ng) ／ markedOldSet F =
      (capMarkMatroid N C cut) ／ markedOldSet F := by
  let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
  let L := P.mapEmbedding f
  have lg : L.E=markedOldSet F := by
    change f '' P.E=_
    rw [pg,image_univ]
    exact markSubtypeMap_range F
  rw [marked_contract_eq_oldMap N C cut ng hF,←lg]
  exact disjointSum_contract_left_explicit _ _ _

omit [Fintype E] in
theorem sender_liftMatroid_restrict_mark (N : Matroid E) (ng : N.E=univ)
    {F : Set E} (P : Matroid (Option F)) (pg : P.E=univ) :
    ((senderLiftMatroid N P pg ng) ↾ markedOldSet F).comap (markSubtypeMap F)=P := by
  let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
  let L := P.mapEmbedding f
  have lg : L.E=markedOldSet F := by
    change f '' P.E=_
    rw [pg,image_univ]
    exact markSubtypeMap_range F
  rw [←lg]
  have K : (senderLiftMatroid N P pg ng) ↾ L.E=L := restrict_disjointSum_left_explicit _ _ _
  rw [K]
  exact comap_map f.injective

theorem appendable_of_actual_sender_image (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ)
    (hAll : C (univ : Set E)) (D : MarkSubdivision N C hAll)
    (F : {G : Set E // C G}) (hFn : F.val.Nonempty) (h0 : ¬C ∅)
    (hN : ∀ i,N.IsNonloop i) :
    let N' := N.comap (Subtype.val : F.val→E)
    let C' (X : Set F.val) := C (Subtype.val '' X)
    let hAll' := senderCut_full_ground N F.property
    let D' := senderLocalSubdivision N C cut ng hN F.property hFn h0
    ∀ (i : ZeroCell N' C' hAll') (j : ZeroCell N C hAll),
      D.model j = senderLiftMatroid N (D'.model i) (D'.ground i) ng →
        receiverMarkedAppendable N C cut hAll D j F := by
  intro N' C' hAll' D' i j e
  have K := sender_lift_exact_closed_cell N C cut hAll F (D'.model i) (D'.ground i)
    i.val.val i.property (D'.polytope i)
  dsimp only at K
  let G (j : {X : Set F.val // C' X}) : {G : Set E // C G} :=
    ⟨Subtype.val '' j.val,j.property⟩
  let J := insert (⟨univ,hAll⟩ : {G : Set E // C G}) (insert F (G '' i.val.val))
  have poly : matroidBasePolytope (D.model j) =
      closedActiveFace (cutCellAmbient N) (cutCellLabels N C) J := by
    rw [e]
    have eqR := marked_contract_eq_oldMap N C cut ng F.property
    let f : Option F.val ↪ Option E := ⟨markSubtypeMap F.val,markSubtypeMap_injective F.val⟩
    let L := (D'.model i).mapEmbedding f
    let R := (N ／ F.val).mapEmbedding (oldEmbed : E ↪ Option E)
    change matroidBasePolytope (L.disjointSum R _) = _
    change matroidBasePolytope (L.disjointSum ((capMarkMatroid N C cut) ／ markedOldSet F.val) _) = _ at K
    rw [disjointSum_congr_right L _ R _ (by
      have lg : L.E=markedOldSet F.val := by
        change f '' (D'.model i).E=_
        rw [D'.ground i,image_univ]
        exact markSubtypeMap_range F.val
      change Disjoint L.E ((N ／ F.val).mapEmbedding oldEmbed).E
      rw [←eqR,lg,contract_ground]
      exact disjoint_sdiff_right) eqR] at K
    exact K
  obtain ⟨x,hx,hJ⟩ := j.val.property
  have xQ : x∈matroidBasePolytope (D.model j) := by
    rw [D.polytope j]
    exact ⟨intrinsicInterior_subset hx,hJ.symm ▸ subset_rfl⟩
  have H := poly ▸ xQ
  refine ⟨hJ ▸ H.2 (mem_insert_of_mem _ (mem_insert _ _)),?_⟩
  rw [e]
  exact sender_liftMatroid_contract_mark N C cut ng F.property (D'.model i) (D'.ground i)

#print axioms appendable_of_actual_sender_image
end KiwiLean.Speyer.Structure.Penultimate
