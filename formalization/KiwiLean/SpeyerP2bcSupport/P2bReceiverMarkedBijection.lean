module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMarkedInverse

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem disjointSum_congr_left' (L L' R : Matroid E) (hd : Disjoint L.E R.E)
    (hd' : Disjoint L'.E R.E) (h : L=L') :
    L.disjointSum R hd=L'.disjointSum R hd' := by
  subst L'
  rfl

omit [Fintype E] in
theorem senderLift_congr' (N : Matroid E) (ng : N.E=univ) {F : Set E}
    (P Q : Matroid (Option F)) (pg : P.E=univ) (qg : Q.E=univ) (h : P=Q) :
    senderLiftMatroid N P pg ng=senderLiftMatroid N Q qg ng := by
  subst Q
  rfl

omit [Fintype E] in
theorem sender_model_eq_of_same_lift (N : Matroid E) (ng : N.E=univ) {F : Set E}
    (P Q : Matroid (Option F)) (pg : P.E=univ) (qg : Q.E=univ)
    (h : senderLiftMatroid N P pg ng=senderLiftMatroid N Q qg ng) : P=Q := by
  rw [←sender_liftMatroid_restrict_mark N ng P pg,←sender_liftMatroid_restrict_mark N ng Q qg,h]

theorem sender_recovers_from_appendable (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ)
    (hAll : C (univ : Set E)) (D : MarkSubdivision N C hAll)
    (F : {G : Set E // C G}) (hFn : F.val.Nonempty) (h0 : ¬C ∅)
    (hN : ∀ i,N.IsNonloop i) (j : ZeroCell N C hAll)
    (happ : receiverMarkedAppendable N C cut hAll D j F) :
    let N' := N.comap (Subtype.val : F.val→E)
    let C' (X : Set F.val) := C (Subtype.val '' X)
    let hAll' := senderCut_full_ground N F.property
    let D' := senderLocalSubdivision N C cut ng hN F.property hFn h0
    ∃! i : ZeroCell N' C' hAll', D.model j = senderLiftMatroid N (D'.model i) (D'.ground i) ng := by
  intro N' C' hAll' D'
  let Q := D.model j
  let L := Q ↾ markedOldSet F.val
  let S := capMarkMatroid N C cut
  let R := S ／ markedOldSet F.val
  let f : Option F.val ↪ Option E := ⟨markSubtypeMap F.val,markSubtypeMap_injective F.val⟩
  let P := L.comap f
  have lg : L.E=markedOldSet F.val := restrict_ground_eq
  have hd : Disjoint L.E R.E := by rw [lg,contract_ground]; exact disjoint_sdiff_right
  have decomp : Q=L.disjointSum R hd := receiverMarkedAppendable_split N C cut hAll D j F happ
  obtain ⟨y,hy,hyI⟩ := j.val.property
  have yQ : y∈matroidBasePolytope Q := by
    rw [D.polytope j]
    exact ⟨intrinsicInterior_subset hy,hyI.symm ▸ subset_rfl⟩
  have cleanT : cleanGround (freeMarked N) := by
    apply freeMarked_clean_of_loopless N ng hN
    obtain ⟨e,he⟩ := hFn
    have H := zRank_mono N (subset_univ ({e} : Set E))
    have R : zRank N ({e} : Set E)=1 := by simp [zRank,(hN e).eRk_eq]
    omega
  have yp := (cleanPolytope_intrinsic_coord _ (capMarkMatroid_ground _ _ _) cleanT hy none).2
  have bases := recover_marked_sender_bases N C cut hAll y (intrinsicInterior_subset hy) yp
    j.val.val hyI j.property F happ.1 L Q lg hd decomp (D.polytope j)
  let A : Set {X : Set F.val // C' X} :=
    {X | (⟨Subtype.val '' X.val,X.property⟩ : {G : Set E // C G})∈j.val.val}
  obtain ⟨pg,poly⟩ := sender_restrict_exact_closed_cell N C cut F j.val.val happ.1 L lg bases
  change matroidBasePolytope P=closedActiveFace (cutCellAmbient N') (cutCellLabels N' C') A at poly
  change P.E=univ at pg
  have pclean : cleanGround P := by
    have hQ : cleanGround (L.disjointSum R hd) := decomp ▸ D.clean j
    have hLc := clean_disjointSum_factor_left L R hd hQ
    exact clean_comap_of_cover L f ((markSubtypeMap_range F.val).trans lg.symm) hLc
  have hsub : matroidBasePolytope P ⊆ matroidBasePolytope (freeMarked N') := by
    change matroidBasePolytope P ⊆ cutCellAmbient N'
    rw [poly]
    exact fun _ h=>h.1
  obtain ⟨V,hV⟩ := P.exists_isBase
  have ne : (matroidBasePolytope P).Nonempty := ⟨baseVector V,baseVector_mem_polytope_iff.mpr hV⟩
  obtain ⟨z,hz⟩ := ne.intrinsicInterior (convex_convexHull ℝ _)
  have inz := sender_recover_interior N F.val Q L R lg hd decomp
    (freeMarked_connected_of_loopless N ng hN) hy yQ pclean hsub hz
  have ha : (⟨univ,hAll'⟩ : {X : Set F.val // C' X})∈A := by
    change (⟨Subtype.val '' (univ : Set F.val),hAll'⟩ : {G : Set E // C G})∈j.val.val
    have e : (⟨Subtype.val '' (univ : Set F.val),hAll'⟩ : {G : Set E // C G})=F :=
      Subtype.ext (mark_subtype_image_univ F.val)
    rw [e]
    exact happ.1
  have zA : z∈intrinsicInterior ℝ (closedActiveFace (cutCellAmbient N') (cutCellLabels N' C') A) :=
    poly ▸ hz
  have K := actual_receiver_active_face (cutCellAmbient N') (cutCellLabels N' C') A ⟨_,ha⟩ zA inz
  let i : ZeroCell N' C' hAll' :=
    ⟨⟨activeLabels (cutCellLabels N' C') z,K.2⟩,(intrinsicInterior_subset zA).2 ha⟩
  have poly' : matroidBasePolytope P=zeroCellClosed N' C' hAll' i := poly.trans K.1.symm
  have eP : D'.model i=P := by
    apply Matroid.ext_isBase ((D'.ground i).trans pg.symm)
    intro B _
    rw [←baseVector_mem_polytope_iff,←baseVector_mem_polytope_iff]
    exact (by rw [show matroidBasePolytope (D'.model i)=zeroCellClosed N' C' hAll' i from D'.polytope i,poly'])
  have lmap : P.mapEmbedding f=L := map_comap (lg.trans (markSubtypeMap_range F.val).symm).subset f.injective.injOn
  have rmap : R=(N ／ F.val).mapEmbedding (oldEmbed : E ↪ Option E) :=
    marked_contract_eq_oldMap N C cut ng F.property
  have lift : senderLiftMatroid N P pg ng=Q := by
    let R' := (N ／ F.val).mapEmbedding (oldEmbed : E ↪ Option E)
    have D' : ∃ d : Disjoint (P.mapEmbedding f).E R'.E,
        senderLiftMatroid N P pg ng=(P.mapEmbedding f).disjointSum R' d := by
      unfold senderLiftMatroid
      exact ⟨_,rfl⟩
    obtain ⟨d,h⟩ := D'
    have hR : R'=R := rmap.symm
    have d' : Disjoint L.E R'.E := by rw [hR]; exact hd
    exact h.trans ((disjointSum_congr_left' _ _ _ d d' lmap).trans
      ((disjointSum_congr_right _ _ _ d' hd hR).trans decomp.symm))
  have eqLift : D.model j=senderLiftMatroid N (D'.model i) (D'.ground i) ng := by
    exact lift.symm.trans (senderLift_congr' N ng _ _ pg (D'.ground i) eP.symm)
  refine ⟨i,eqLift,fun k hk=>?_⟩
  have model := sender_model_eq_of_same_lift N ng _ _ (D'.ground k) (D'.ground i) (hk.symm.trans eqLift)
  apply zeroCell_index_injective N' C' hAll'
  rw [←D'.polytope k,←D'.polytope i,model]

#print axioms sender_recovers_from_appendable
end KiwiLean.Speyer.Structure.Penultimate
