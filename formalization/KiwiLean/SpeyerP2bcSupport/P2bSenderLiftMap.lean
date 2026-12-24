module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderLocalSubdivision

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem disjointSum_congr_right (L R R' : Matroid E) (hd : Disjoint L.E R.E)
    (hd' : Disjoint L.E R'.E) (h : R=R') :
    L.disjointSum R hd=L.disjointSum R' hd' := by
  subst R'
  rfl

noncomputable def senderLiftMatroid (N : Matroid E) {F : Set E}
    (P : Matroid (Option F)) (pg : P.E=univ) (ng : N.E=univ) : Matroid (Option E) :=
  let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
  let L := P.mapEmbedding f
  let R := (N ／ F).mapEmbedding (oldEmbed : E ↪ Option E)
  L.disjointSum R (by
    have l : L.E=markedOldSet F := by
      change f '' P.E=_
      rw [pg,image_univ]
      exact markSubtypeMap_range F
    have r : R.E=(markedOldSet F)ᶜ := by
      change Option.some '' (N ／ F).E=_
      rw [contract_ground,ng,←compl_eq_univ_sdiff,←marked_old_complement_image]
    rw [l,r]
    exact disjoint_compl_right)

theorem sender_lift_into_receiver_package (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ)
    (hAll : C (univ : Set E)) (D : MarkSubdivision N C hAll)
    (F : {G : Set E // C G}) (hFn : F.val.Nonempty) (h0 : ¬C ∅)
    (hN : ∀ i,N.IsNonloop i) (hCleanR : cleanGround (N ／ F.val))
    (pureStrict : ∀ X : Set E, X.Nonempty → alwaysSaturated (N ／ F.val) X →
      zRank (N ／ F.val) X < zRank N X) :
    let N' := N.comap (Subtype.val : F.val→E)
    let C' (X : Set F.val) := C (Subtype.val '' X)
    let hAll' := senderCut_full_ground N F.property
    let D' := senderLocalSubdivision N C cut ng hN F.property hFn h0
    ∀ i : ZeroCell N' C' hAll', ∃! j : ZeroCell N C hAll,
      D.model j = senderLiftMatroid N (D'.model i) (D'.ground i) ng := by
  intro N' C' hAll' D' i
  let P := D'.model i
  let f : Option F.val ↪ Option E := ⟨markSubtypeMap F.val,markSubtypeMap_injective F.val⟩
  let L := P.mapEmbedding f
  let R := (N ／ F.val).mapEmbedding (oldEmbed : E ↪ Option E)
  let S := capMarkMatroid N C cut
  have lg : L.E=markedOldSet F.val := by
    change f '' P.E=_
    rw [D'.ground i,image_univ]
    exact markSubtypeMap_range F.val
  have rg : R.E=(markedOldSet F.val)ᶜ := by
    change Option.some '' (N ／ F.val).E=_
    rw [contract_ground,ng,←compl_eq_univ_sdiff,←marked_old_complement_image]
  have hd : Disjoint L.E R.E := by rw [lg,rg]; exact disjoint_compl_right
  let Q := L.disjointSum R hd
  have H' : Q=senderLiftMatroid N P (D'.ground i) ng := rfl
  have qg : Q.E=univ := by rw [disjointSum_ground_eq,lg,rg,union_compl_self]
  have clean : cleanGround Q := clean_disjointSum_of_factors L R hd
    (clean_mapEmbedding P f (D'.clean i)) (clean_mapEmbedding _ oldEmbed hCleanR)
  let G (j : {X : Set F.val // C' X}) : {G : Set E // C G} :=
    ⟨Subtype.val '' j.val,j.property⟩
  let J := insert (⟨univ,hAll⟩ : {G : Set E // C G}) (insert F (G '' i.val.val))
  have poly : matroidBasePolytope Q=closedActiveFace (cutCellAmbient N) (cutCellLabels N C) J := by
    have K := sender_lift_exact_closed_cell N C cut hAll F P (D'.ground i) i.val.val i.property (D'.polytope i)
    dsimp only at K
    have eqR : S ／ markedOldSet F.val = R := marked_contract_eq_oldMap N C cut ng F.property
    change matroidBasePolytope (L.disjointSum (S ／ markedOldSet F.val) _) =
      closedActiveFace (cutCellAmbient N) (cutCellLabels N C) J at K
    have H := disjointSum_congr_right L (S ／ markedOldSet F.val) R
      (by rw [lg,contract_ground]; exact disjoint_sdiff_right) hd eqR
    rw [H] at K
    exact K
  obtain ⟨y,hy,hyI⟩ := i.val.property
  have yP : y∈matroidBasePolytope P := by
    rw [D'.polytope i]
    exact ⟨intrinsicInterior_subset hy,hyI.symm ▸ subset_rfl⟩
  have conn : CircuitConnected (freeMarked N') := by
    apply freeMarked_connected_of_loopless N'
    · change (N.comap (Subtype.val : F.val→E)).E=univ
      rw [comap_ground_eq,ng,preimage_univ]
    · intro a
      change (N.comap (Subtype.val : F.val→E)).IsNonloop a
      rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
      exact ⟨hN a.val,Subtype.val_injective.injOn⟩
  have hsubS : matroidBasePolytope Q ⊆ matroidBasePolytope S := by
    rw [poly,marked_full_anchor_specialized N C cut hAll]
    intro x hx
    exact ⟨hx.1,singleton_subset_iff.mpr (hx.2 (mem_insert _ _))⟩
  have hsub : matroidBasePolytope Q ⊆ matroidBasePolytope (freeMarked N) :=
    fun x hx=>marked_specialized_mem_free N C cut hAll (hsubS hx)
  obtain ⟨B,hB⟩ := Q.exists_isBase
  have ne : (matroidBasePolytope Q).Nonempty := ⟨baseVector B,baseVector_mem_polytope_iff.mpr hB⟩
  obtain ⟨x,hx⟩ := ne.intrinsicInterior (convex_convexHull ℝ _)
  have xP := sender_lift_intrinsic N C cut ng F.property P (D'.ground i) conn hy yP pureStrict hd clean hsubS hsub hx
  have hxJ : x∈intrinsicInterior ℝ (closedActiveFace (cutCellAmbient N) (cutCellLabels N C) J) := poly ▸ hx
  have hh : (⟨univ,hAll⟩ : {G : Set E // C G})∈J := mem_insert _ _
  have K := actual_receiver_active_face (cutCellAmbient N) (cutCellLabels N C) J ⟨_,hh⟩ hxJ xP
  let j : ZeroCell N C hAll := ⟨⟨activeLabels (cutCellLabels N C) x,K.2⟩,(intrinsicInterior_subset hxJ).2 hh⟩
  have jpoly : matroidBasePolytope Q=zeroCellClosed N C hAll j := poly.trans K.1.symm
  have qJ : D.model j=Q := by
    apply Matroid.ext_isBase ((D.ground j).trans qg.symm)
    intro U _
    rw [←baseVector_mem_polytope_iff,←baseVector_mem_polytope_iff,D.polytope j,jpoly]
  refine ⟨j,qJ.trans H',fun k kQ=>?_⟩
  apply zeroCell_index_injective N C hAll
  rw [←D.polytope k,←D.polytope j,kQ,qJ,H']

#print axioms sender_lift_into_receiver_package
end KiwiLean.Speyer.Structure.Penultimate
