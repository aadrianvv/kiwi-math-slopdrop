module

public import KiwiLean.SpeyerP2bcSupport.P2bCapReverse

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type*} [Fintype E]

omit [Fintype E] in
private theorem capOldPreimage {F : Set E} {U : Set E} (h : U⊆F) :
    Subtype.val '' ((Subtype.val : F→E) ⁻¹' U)=U := by
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩; exact hj
  · intro hi; exact ⟨⟨i,h hi⟩,hi,rfl⟩

theorem freeCapRegion_of_clipped_hull (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (x : E→ℝ) (p : ℝ) (F : Set E)
    (hg : N.E=univ) (hF : C F) (hAll : C (univ : Set E))
    (hr : ∀ U,subsetMass x U≤zRank N U) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ)
    (hcap :
      let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
        (cutOnSubtype_modular N C cut F)
      let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
      let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
      withMarkCoordinate x p∈convexHull ℝ (eligibleCapVertices F S T)) :
    freeCapRegion (zRank N) C (subsetMass x) p F := by
  classical
  let L := N.comap (Subtype.val : F→E)
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let S := capMarkMatroid L (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  change withMarkCoordinate x p ∈ convexHull ℝ (eligibleCapVertices F S T) at hcap
  obtain ⟨u,v,hu,hv,_,eq⟩ := (mem_eligible_cap_hull_iff _ _ _ _).mp hcap
  have lu (i : F) : u (some i)=x i := by
    have H := congrFun eq (some (i.val))
    simpa [capCoordinateInclusion,withMarkCoordinate,i.property] using H
  have lv (i : (Fᶜ : Set E)) : v (some i)=x i := by
    have H := congrFun eq (some (i.val))
    have hi : i.val∉F := i.property
    simpa [capCoordinateInclusion,withMarkCoordinate,hi] using H
  have addMark : u none+v none=p := congrFun eq none
  have ueq : u=withMarkCoordinate (x ∘ (Subtype.val : F→E)) (u none) := by
    funext j; cases j with | none => rfl | some i => exact lu i
  have veq : v=withMarkCoordinate (x ∘ (Subtype.val : (Fᶜ : Set E)→E)) (v none) := by
    funext j; cases j with | none => rfl | some i => exact lv i
  have lr (U : Set F) : zRank L U=zRank N (Subtype.val '' U) := by simp [L,zRank]
  have qr (U : Set (Fᶜ : Set E)) :
      zRank Q U=zRank N (F∪Subtype.val '' U)-zRank N F := by
    have H := zRank_contract_add N (hg.symm ▸ subset_univ F)
      (show Subtype.val '' U ⊆ N.E\F by rintro _ ⟨i,_,rfl⟩; exact ⟨hg ▸ mem_univ _,i.property⟩)
    rw [union_comm] at H
    have J : zRank Q U=zRank (N ／ F) (Subtype.val '' U) := by simp [Q,zRank]
    omega
  have markLeft : u none=(zRank N F:ℝ)-subsetMass x F := by
    have H := basePolytope_mass_ground hu
    have img : Subtype.val '' (univ : Set F)=F := by ext i; simp
    rw [capMarkMatroid_ground,capMarkMatroid_rank,markedRank,preimage_univ,lr,img] at H
    conv at H => lhs; rw [ueq,subsetMass_withMarkCoordinate,preimage_univ,subsetMass_subtype_image,img]
    simp [hF] at H
    linarith
  have markRight : v none=capValue (zRank N) (subsetMass x) p F := by
    unfold capValue
    linarith
  apply (freeCapRegion_iff_factors (zRank N) C (zRank_submod N) cut (subsetMass x) p F
    hF hAll (by simp [subsetMass]) (subsetMass_modular x) hr hp ht).mpr
  refine ⟨markRight ▸ basePolytope_coordinate_nonneg hv none, ?_, ?_⟩
  · intro Y hY
    let V : Set (↑(Fᶜ : Set E)) := Subtype.val ⁻¹' Y
    have epi : Subtype.val '' V=Y := capOldPreimage hY
    have ep : Option.some ⁻¹' (Option.some '' V)=V := (Option.some_injective _).preimage_image V
    have H := basePolytope_rank_bounds hv (Option.some '' V)
    rw [capMarkMatroid_rank,markedRank,ep,qr,epi] at H
    conv at H => lhs; rw [veq,subsetMass_withMarkCoordinate,ep,subsetMass_subtype_image,epi]
    simpa using H
  · intro U hU
    let V : Set F := Subtype.val ⁻¹' U
    have epi : Subtype.val '' V=U := capOldPreimage hU
    have ep : Option.some ⁻¹' (insert none (Option.some '' V))=V := by ext i; simp
    have H := basePolytope_rank_bounds hu (insert none (Option.some '' V))
    rw [capMarkMatroid_rank,markedRank,ep,lr,epi] at H
    conv at H => lhs; rw [ueq,subsetMass_withMarkCoordinate,ep,subsetMass_subtype_image,epi,markLeft]
    by_cases h : C U <;> simpa [h] using H

#print axioms freeCapRegion_of_clipped_hull
end KiwiLean.Speyer.Structure.Penultimate
