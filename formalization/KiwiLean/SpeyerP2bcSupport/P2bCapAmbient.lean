module

public import KiwiLean.SpeyerP2bcSupport.P2bCapCover

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

/-- Every coupled cap point belongs to the free extension, independently
of the rank-polytope description of the cap in that extension. -/
theorem clipped_hull_mem_free_extension (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) (hG : N.E=univ) (hF : C F)
    (z : Option E → ℝ)
    (hcap :
      let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
        (cutOnSubtype_modular N C cut F)
      let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
      let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
      z∈convexHull ℝ (eligibleCapVertices F S T)) :
    z∈matroidBasePolytope (capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)) := by
  classical
  let L := N.comap (Subtype.val : F→E)
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let S := capMarkMatroid L (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  change z ∈ convexHull ℝ (eligibleCapVertices F S T) at hcap
  obtain ⟨u,v,hu,hv,hm,eq⟩ := (mem_eligible_cap_hull_iff _ _ _ _).mp hcap
  let x (i : E) := z (some i)
  let p := z none
  have zeq : z=withMarkCoordinate x p := by funext j; cases j <;> rfl
  have lu (i : F) : u (some i)=x i := by
    have H := congrFun eq (some (i.val))
    simpa [capCoordinateInclusion,x,i.property] using H
  have lv (i : (Fᶜ : Set E)) : v (some i)=x i := by
    have H := congrFun eq (some (i.val))
    have hi : i.val∉F := i.property
    simpa [capCoordinateInclusion,x,hi] using H
  have addMark : u none+v none=p := congrFun eq none
  have p1 : p≤1 := addMark ▸ hm
  have ueq : u=withMarkCoordinate (x ∘ (Subtype.val : F→E)) (u none) := by
    funext j; cases j with | none => rfl | some i => exact lu i
  have veq : v=withMarkCoordinate (x ∘ (Subtype.val : (Fᶜ : Set E)→E)) (v none) := by
    funext j; cases j with | none => rfl | some i => exact lv i
  have lr (U : Set F) : zRank L U=zRank N (Subtype.val '' U) := by simp [L,zRank]
  have qr (U : Set (Fᶜ : Set E)) :
      zRank Q U=zRank N (F∪Subtype.val '' U)-zRank N F := by
    have H := zRank_contract_add N (hG.symm ▸ subset_univ F)
      (show Subtype.val '' U ⊆ N.E\F by rintro _ ⟨i,_,rfl⟩; exact ⟨hG ▸ mem_univ _,i.property⟩)
    rw [union_comm] at H
    have J : zRank Q U=zRank (N ／ F) (Subtype.val '' U) := by simp [Q,zRank]
    omega
  have mass (A : Set E) (B : Set E) (h : Disjoint A B) :
      subsetMass x (A∪B)=subsetMass x A+subsetMass x B := by
    have H := subsetMass_modular x A B
    rwa [Set.disjoint_iff_inter_eq_empty.mp h,show subsetMass x ∅=0 by simp [subsetMass],zero_add,eq_comm] at H
  have both : subsetMass x univ+p=zRank N univ := by
    have H := basePolytope_mass_ground hu
    have J := basePolytope_mass_ground hv
    have iL : Subtype.val '' (univ : Set F)=F := by ext i; simp
    have iR : Subtype.val '' (univ : Set (↑(Fᶜ : Set E)))=Fᶜ := by ext i; simp
    rw [capMarkMatroid_ground,capMarkMatroid_rank,markedRank,preimage_univ,lr,iL] at H
    rw [capMarkMatroid_ground,capMarkMatroid_rank,markedRank,preimage_univ] at J
    conv at H => lhs; rw [ueq,subsetMass_withMarkCoordinate,preimage_univ,subsetMass_subtype_image,iL]
    conv at J => lhs; rw [veq,subsetMass_withMarkCoordinate,preimage_univ,subsetMass_subtype_image,iR]
    simp [hF] at H
    simp [spansRankCut] at J
    rw [qr,iR,union_compl_self,Int.cast_sub] at J
    have Hm := mass F Fᶜ disjoint_compl_right
    rw [union_compl_self] at Hm
    linarith
  have oldBound (U : Set E) : subsetMass x U≤zRank N U := by
    let A : Set F := Subtype.val ⁻¹' U
    let B : Set (↑(Fᶜ : Set E)) := Subtype.val ⁻¹' U
    have iL : Subtype.val '' A=U∩F := by ext i; simp [A, and_comm]
    have iR : Subtype.val '' B=U\F := by ext i; simp [B, Set.mem_sdiff,and_comm]
    have HL := basePolytope_rank_bounds hu (Option.some '' A)
    have HR := basePolytope_rank_bounds hv (Option.some '' B)
    have epL : Option.some ⁻¹' (Option.some '' A)=A := (Option.some_injective _).preimage_image A
    have epR : Option.some ⁻¹' (Option.some '' B)=B := (Option.some_injective _).preimage_image B
    rw [capMarkMatroid_rank,markedRank,epL,lr,iL] at HL
    rw [capMarkMatroid_rank,markedRank,epR,qr,iR] at HR
    conv at HL => lhs; rw [ueq,subsetMass_withMarkCoordinate,epL,subsetMass_subtype_image,iL]
    conv at HR => lhs; rw [veq,subsetMass_withMarkCoordinate,epR,subsetMass_subtype_image,iR]
    simp at HL HR
    have Hm := mass (U∩F) (U\F) (disjoint_sdiff_right.mono_left inter_subset_right)
    rw [inter_union_sdiff] at Hm
    have R := zRank_submod N U F
    change zRank N (U∩F)+zRank N (U∪F)≤zRank N U+zRank N F at R
    rw [union_comm] at R
    have R' : (zRank N (U∩F):ℝ)+zRank N (F∪U)≤zRank N U+zRank N F := by exact_mod_cast R
    linarith
  have x0 (i : E) : 0≤x i := by
    by_cases h : i∈F
    · rw [←lu ⟨i,h⟩]; exact basePolytope_coordinate_nonneg hu _
    · rw [←lv ⟨i,h⟩]; exact basePolytope_coordinate_nonneg hv _
  rw [zeq]
  apply finite_rank_region_mem_base_polytope _ (capMarkMatroid_ground _ _ _) _
  · intro U
    rw [subsetMass_withMarkCoordinate,capMarkMatroid_rank,markedRank]
    by_cases h : none∈U
    · by_cases c : spansRankCut N (Option.some ⁻¹' U)
      · have K := subsetMass_mono x x0 (subset_univ (Option.some ⁻¹' U))
        have c' := c
        unfold spansRankCut at c'
        rw [ite_eq_left h,ite_eq_right (not_and_of_not_right _ (not_not_intro c)),add_zero,c']
        linarith
      · simp only [h,c,ite_true,not_false_eq_true,and_self,Int.cast_add,Int.cast_one]
        linarith [oldBound (Option.some ⁻¹' U)]
    · simpa [h] using oldBound (Option.some ⁻¹' U)
  · simpa [subsetMass_withMarkCoordinate,capMarkMatroid_rank,markedRank,spansRankCut] using both

#print axioms clipped_hull_mem_free_extension
end KiwiLean.Speyer.Structure.Penultimate
