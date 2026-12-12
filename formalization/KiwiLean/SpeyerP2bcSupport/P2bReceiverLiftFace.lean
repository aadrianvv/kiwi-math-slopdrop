module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverExactCell
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedFaceMatroid

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem marked_full_anchor_specialized (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E)) :
    matroidBasePolytope (capMarkMatroid N C cut) =
      closedActiveFace (matroidBasePolytope (freeMarked N))
        (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) {⟨univ,hAll⟩} := by
  ext y
  let x (i : E) := y (some i)
  let p := y none
  have E' : y=withMarkCoordinate x p := by funext i; cases i <;> rfl
  change _ ↔ y∈matroidBasePolytope (freeMarked N) ∧ ({⟨univ,hAll⟩} : Set {G : Set E // C G})⊆activeLabels (fun G=>freeMarkedHyperCut N G.val) y
  rw [singleton_subset_iff,markedActiveLabel_iff]
  constructor
  · intro hs
    have hy := marked_specialized_mem_free N C cut hAll hs
    obtain ⟨_,hr,hp,ht⟩ := freeMarked_point_conditions N y hy
    refine ⟨hy,?_⟩
    rw [freeCapRegion,freeMarked_zero_label_value N hy]
    exact (zeroCapRegion_iff_specialized_polytope N C cut x p hAll hr hp ht).mpr (E' ▸ hs)
  · rintro ⟨hy,hy'⟩
    obtain ⟨_,hr,hp,ht⟩ := freeMarked_point_conditions N y hy
    rw [freeCapRegion,freeMarked_zero_label_value N hy] at hy'
    exact E' ▸ (zeroCapRegion_iff_specialized_polytope N C cut x p hAll hr hp ht).mp hy'

theorem marked_full_anchor_base_mem (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (B : Set (Option E))
    (hB : (capMarkMatroid N C cut).IsBase B)
    (hs : ∀ F∈A,(capMarkMatroid N C cut).IsBasis (B∩markedOldSet F.val) (markedOldSet F.val)) :
    baseVector B∈closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A := by
  let y := baseVector B
  have hyS := baseVector_mem_polytope_iff.mpr hB
  have hyp := marked_full_anchor_specialized N C cut hAll ▸ hyS
  have ha := hyp.2 (mem_singleton (⟨univ,hAll⟩ : {G : Set E // C G}))
  have hy := hyp.1
  refine ⟨hy,fun F hF=>?_⟩
  apply (markedActiveLabel_iff N C F y).mpr
  have hf := zRank_eq_zCard_of_basis (hs F hF)
  have r : zRank (capMarkMatroid N C cut) (markedOldSet F.val)=zRank N F.val := by
    rw [capMarkMatroid_rank,markedRank]
    have e : Option.some ⁻¹' (markedOldSet F.val)=F.val := by ext i; simp [markedOldSet]
    rw [e]
    simp [F.property]
  rw [r] at hf
  have z : capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) F.val=0 := by
    rw [←markedHyperCut_value]
    change subsetMass (baseVector B) (markedOldSet F.val)-(zRank N F.val:ℝ)=0
    rw [subsetMass_baseVector,←hf,sub_self]
  rw [freeCapRegion,z]
  have H := (markedActiveLabel_iff N C ⟨univ,hAll⟩ y).mp ha
  rw [freeCapRegion,freeMarked_zero_label_value N hy] at H
  exact H

theorem lift_marked_active_closed_face (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (Q : Matroid (Option E)) (qG : Q.E=univ)
    (hB : ∀ B, Q.IsBase B ↔ (capMarkMatroid N C cut).IsBase B ∧
      ∀ F∈A,(capMarkMatroid N C cut).IsBasis (B∩markedOldSet F.val) (markedOldSet F.val)) :
    matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A := by
  classical
  let P := matroidBasePolytope (freeMarked N)
  let L := fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val
  let S := capMarkMatroid N C cut
  let ft : Fintype {G : Set E // C G} := Fintype.ofFinite _
  obtain ⟨B,hq⟩ := Q.exists_isBase
  have H := (hB B).mp hq
  have hne : (closedActiveFace P L A).Nonempty :=
    ⟨baseVector B,marked_full_anchor_base_mem N C cut hAll A B H.1 H.2⟩
  obtain ⟨Q',q'g,hq'⟩ := closedActiveFace_model_of_anchor P L hA hne S
    (marked_full_anchor_specialized N C cut hAll)
  have e : Q=Q' := Matroid.ext_isBase (qG.trans (q'g.trans (capMarkMatroid_ground _ _ _)).symm)
    (fun B _=>(hB B).trans (marked_zero_cell_base_iff N C cut hAll A hA Q' hq' B).symm)
  exact e.symm ▸ hq'

#print axioms lift_marked_active_closed_face
end KiwiLean.Speyer.Structure.Penultimate
