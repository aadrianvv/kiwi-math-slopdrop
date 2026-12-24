module

public import KiwiLean.SpeyerP2bcSupport.P2bActiveChamber
public import KiwiLean.SpeyerP2bcSupport.P2bCapSubdivision

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Topology BigOperators Classical
variable {E : Type} [Fintype E]

noncomputable def subsetMassLinear {F : Type*} [Fintype F] (U : Set F) : (F→ℝ)→ₗ[ℝ]ℝ where
  toFun x := subsetMass x U
  map_add' u v := by
    classical
    simp only [subsetMass,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈U <;> simp [h]
  map_smul' c v := by
    classical
    simp only [subsetMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈U <;> simp [h]

noncomputable def freeMarkedHyperCut (N : Matroid E) (F : Set E) : HyperCut (Option E→ℝ) :=
  ((subsetMassLinear (insert none (Option.some '' F))).toContinuousLinearMap,zRank N F)

theorem markedHyperCut_value (N : Matroid E) (F : Set E) (y : Option E→ℝ) :
    (freeMarkedHyperCut N F).1 y-(freeMarkedHyperCut N F).2 =
      capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) F := by
  classical
  have H : y=withMarkCoordinate (fun i=>y (some i)) (y none) := by
    funext j; cases j <;> rfl
  change subsetMass y (insert none (Option.some '' F))-(zRank N F:ℝ)=_
  conv_lhs => lhs; rw [H,subsetMass_withMarkCoordinate]
  have ep : Option.some ⁻¹' (insert none (Option.some '' F))=F := by ext i; simp
  rw [ep,ite_eq_left (mem_insert _ _)]
  rfl

theorem markedActiveLabel_iff (N : Matroid E) (C : Set E→Prop)
    (F : {G : Set E // C G}) (y : Option E→ℝ) :
    F∈activeLabels (fun H : {G : Set E // C G} =>freeMarkedHyperCut N H.val) y ↔
      freeCapRegion (zRank N) C (subsetMass (fun i=>y (some i))) (y none) F.val := by
  change (∀ G : {G : Set E // C G}, _) ↔ _
  simp only [markedHyperCut_value,freeCapRegion]
  exact ⟨fun h G hG=>h ⟨G,hG⟩,fun h G=>h G.val G.property⟩

theorem freeMarked_signed_interior_faces (N : Matroid E) (C : Set E→Prop)
    (hAll : C (univ : Set E)) (y : Option E→ℝ) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
    let I := signedActiveLabels P L
    let finiteI : Finite I := by dsimp [I,signedActiveLabels]; infer_instance
    let inst : Fintype I := Fintype.ofFinite I
    indicator P y=∑ A : I,
      (-1:ℚ)^(polyDim P+polyDim (closedActiveFace P L A.val))*indicator (closedActiveFace P L A.val) y := by
  classical
  let inst : Nonempty {G : Set E // C G} := ⟨⟨univ,hAll⟩⟩
  let instJ : Fintype {G : Set E // C G} := Fintype.ofFinite _
  let M := freeMarked N
  let P := matroidBasePolytope M
  let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
  let I := signedActiveLabels P L
  let finite : Finite I := by dsimp [I,signedActiveLabels,L]; infer_instance
  let instI : Fintype I := Fintype.ofFinite _
  have cP : IsClosed P :=
    ((Set.toFinite {B | M.IsBase B}).image (baseVector (E:=Option E))).isCompact_convexHull
      (𝕜 := ℝ) |>.isClosed
  exact signed_active_face_identity P (convex_convexHull ℝ _) cP L y

theorem marked_singleton_cap_eq_hull (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hG : N.E=univ) (hAll : C (univ : Set E))
    (F : {G : Set E // C G}) :
    closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) {F} =
      markedCapHull N C cut F.val := by
  classical
  ext z
  let x (i : E) := z (some i)
  let p := z none
  have eq : z=withMarkCoordinate x p := by funext j; cases j <;> rfl
  change (z∈matroidBasePolytope (freeMarked N) ∧ {F}⊆activeLabels _ z) ↔ _
  rw [singleton_subset_iff,markedActiveLabel_iff]
  constructor
  · rintro ⟨hz,hcap⟩
    obtain ⟨x₀,hr,hp,ht⟩ := freeMarked_point_conditions N z hz
    rw [eq,markedCapHull]
    exact freeCapRegion_mem_clipped_hull N C cut x p F.val hG x₀ F.property hAll hr hp ht hcap
  · intro h
    have H := clipped_hull_mem_free_extension N C cut F.val hG F.property z h
    obtain ⟨_,hr,hp,ht⟩ := freeMarked_point_conditions N z H
    exact ⟨H,freeCapRegion_of_clipped_hull N C cut x p F.val hG F.property hAll hr hp ht (eq ▸ h)⟩

theorem markedCapHull_has_matroidModel (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) {F : Set E} (hF : C F) :
    ∃ M : Matroid (Option E), M.E=univ ∧ matroidBasePolytope M=markedCapHull N C cut F := by
  classical
  let L := N.comap (Subtype.val : F→E)
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let S := capMarkMatroid L (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  have lG : L.E=univ := by simp [L,hg]
  have qG : Q.E=univ := by ext i; simp [Q,hg]
  have lU : C (Subtype.val '' (univ : Set F)) := by simpa using hF
  have sG : S.E=univ := capMarkMatroid_ground _ _ _
  have tG : T.E=univ := capMarkMatroid_ground _ _ _
  have sN : ¬S.IsColoop none := capMarkMatroid_notColoop _ _ _ lG lU
  have tN : ¬T.IsColoop none := capMarkMatroid_notColoop _ _ _ qG rfl
  let M := seriesJoin (liftCapFactor F S) (liftCapFactor Fᶜ T) none
    (liftCapFactor_disjointExceptMark F S T sG tG)
    (liftCapFactor_notColoop F S sN) (liftCapFactor_notColoop Fᶜ T tN)
  refine ⟨M,?_,?_⟩
  · have H : M.E=(liftCapFactor F S).E∪(liftCapFactor Fᶜ T).E := rfl
    rw [H,liftCapFactor_ground F S sG,liftCapFactor_ground _ T tG]
    ext i
    cases i <;> simp [em]
  · change convexHull ℝ (matroidBaseVertices M)=convexHull ℝ (eligibleCapVertices F S T)
    rw [eligibleCapVertices_eq_series_vertices F S T sG tG sN tN]

#print axioms markedCapHull_has_matroidModel
#print axioms marked_singleton_cap_eq_hull
#print axioms freeMarked_signed_interior_faces
end KiwiLean.Speyer.Structure.Penultimate
