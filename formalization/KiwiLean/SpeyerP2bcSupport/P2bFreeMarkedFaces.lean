module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorClean

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type} [Fintype E]

theorem freeMarked_faces_are_clean_matroids (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (hClean : cleanGround (freeMarked N)) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
    ∀ A : signedActiveLabels P L, ∃ M : Matroid (Option E),
      M.E=univ ∧ cleanGround M ∧ matroidBasePolytope M=closedActiveFace P L A.val := by
  classical
  let P := matroidBasePolytope (freeMarked N)
  let L := fun F : {G : Set E // C G} => freeMarkedHyperCut N F.val
  let ft : Fintype {G : Set E // C G} := Fintype.ofFinite _
  let ni : Nonempty {G : Set E // C G} := ⟨⟨univ,hAll⟩⟩
  change ∀ A : signedActiveLabels P L, ∃ M : Matroid (Option E),
    M.E=univ ∧ cleanGround M ∧ matroidBasePolytope M=closedActiveFace P L A.val
  intro A
  obtain ⟨y,hy,hActive⟩ := A.property
  have act : (activeLabels L y).Nonempty := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset {G : Set E // C G})
      (fun i=>(L i).1 y-(L i).2) Finset.univ_nonempty
    exact ⟨j,fun i=>hj i (Finset.mem_univ _)⟩
  obtain ⟨a,ha⟩ := hActive ▸ act
  obtain ⟨M,hM,he⟩ := markedCapHull_has_matroidModel N C cut hg a.property
  have he' : matroidBasePolytope M=closedActiveFace P L {a} :=
    he.trans (marked_singleton_cap_eq_hull N C cut hg hAll a).symm
  have ane : (closedActiveFace P L A.val).Nonempty :=
    ⟨y,intrinsicInterior_subset hy,hActive.symm ▸ subset_rfl⟩
  obtain ⟨Q,hQ,hQe⟩ := closedActiveFace_model_of_anchor P L ha ane M he'
  have yc : y∈matroidBasePolytope Q := by rw [hQe]; exact ⟨intrinsicInterior_subset hy,hActive.symm ▸ subset_rfl⟩
  exact ⟨Q,hQ.trans hM,cleanPolytope_of_strict_coord Q yc
    (cleanPolytope_intrinsic_coord _ (capMarkMatroid_ground _ _ _) hClean hy),hQe⟩

#print axioms freeMarked_faces_are_clean_matroids
end KiwiLean.Speyer.Structure.Penultimate
