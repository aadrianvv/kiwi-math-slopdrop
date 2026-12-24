module

public import KiwiLean.SpeyerP2bcSupport.P2bCapAmbient

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def freeMarked (N : Matroid E) : Matroid (Option E) :=
  capMarkMatroid N (spansRankCut N) (spansRankCut_modular N)

noncomputable def markedCapHull (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) : Set (Option E→ℝ) :=
  let S := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
    (cutOnSubtype_modular N C cut F)
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  let T := capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)
  convexHull ℝ (eligibleCapVertices F S T)

theorem freeMarked_point_conditions (N : Matroid E) (z : Option E→ℝ)
    (hz : z∈matroidBasePolytope (freeMarked N)) :
    let x := fun i=>z (some i)
    let p := z none
    (∀ i, 0≤x i) ∧ (∀ U,subsetMass x U≤zRank N U) ∧ p≤1 ∧
      subsetMass x univ+p=zRank N univ := by
  classical
  let x (i : E) := z (some i)
  let p := z none
  have eq : z=withMarkCoordinate x p := by funext j; cases j <;> rfl
  change (∀ i, 0≤x i) ∧ (∀ U,subsetMass x U≤zRank N U) ∧ p≤1 ∧
      subsetMass x univ+p=zRank N univ
  refine ⟨fun i=>basePolytope_coordinate_nonneg hz _,?_,?_,?_⟩
  · intro U
    have H := basePolytope_rank_bounds hz (Option.some '' U)
    have ep : Option.some ⁻¹' (Option.some '' U)=U := (Option.some_injective _).preimage_image U
    rw [eq,subsetMass_withMarkCoordinate,freeMarked,capMarkMatroid_rank,markedRank,ep] at H
    simpa using H
  · have H := basePolytope_rank_bounds hz ({none}:Set (Option E))
    have L : zRank (freeMarked N) ({none}:Set (Option E))≤1 := by
      simpa [zCard] using (matroid_zRank_finite_axioms (freeMarked N)).card_le ({none}:Set (Option E))
    rw [eq,subsetMass_withMarkCoordinate] at H
    simp [subsetMass] at H
    exact H.trans (by exact_mod_cast L)
  · have H := basePolytope_mass_ground hz
    rw [eq,subsetMass_withMarkCoordinate,freeMarked,capMarkMatroid_ground,
      capMarkMatroid_rank,markedRank] at H
    simpa [spansRankCut] using H

theorem marked_specialized_mem_free (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    {z : Option E→ℝ} (hz : z∈matroidBasePolytope (capMarkMatroid N C cut)) :
    z∈matroidBasePolytope (freeMarked N) := by
  classical
  apply finite_rank_region_mem_base_polytope _ (capMarkMatroid_ground _ _ _) _
  · intro U
    have H := basePolytope_rank_bounds hz U
    apply H.trans
    have hc : spansRankCut N (Option.some ⁻¹' U) → C (Option.some ⁻¹' U) :=
      fun h=>cut.sameRank (subset_univ _) h hAll
    rw [capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank]
    by_cases hn : none∈U <;> by_cases hs : spansRankCut N (Option.some ⁻¹' U) <;>
      by_cases ht : C (Option.some ⁻¹' U) <;> simp_all
  · have H := basePolytope_mass_ground hz
    rw [capMarkMatroid_ground,capMarkMatroid_rank,markedRank] at H
    rw [capMarkMatroid_rank,markedRank]
    simpa [hAll,spansRankCut] using H

theorem freeMarked_cap_cover (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hG : N.E=univ) (hAll : C (univ : Set E))
    (z : Option E→ℝ) :
    z∈matroidBasePolytope (freeMarked N) ↔
      z∈matroidBasePolytope (capMarkMatroid N C cut) ∨
      ∃ F, C F ∧ F≠univ ∧ z∈markedCapHull N C cut F := by
  classical
  let x (i : E) := z (some i)
  let p := z none
  have eq : z=withMarkCoordinate x p := by funext j; cases j <;> rfl
  constructor
  · intro hz
    obtain ⟨x0,hr,hp,ht⟩ := freeMarked_point_conditions N z hz
    obtain h | ⟨F,hF,hne,_,h⟩ := specialized_or_positive_cap N C cut x p hAll hr hp ht
    · exact Or.inl (eq ▸ h)
    · apply Or.inr
      refine ⟨F,hF,hne,?_⟩
      rw [eq,markedCapHull]
      exact freeCapRegion_mem_clipped_hull N C cut x p F hG x0 hF hAll hr hp ht h
  · rintro (h | ⟨F,hF,_,h⟩)
    · exact marked_specialized_mem_free N C cut hAll h
    · exact clipped_hull_mem_free_extension N C cut F hG hF z h

#print axioms freeMarked_cap_cover
end KiwiLean.Speyer.Structure.Penultimate
