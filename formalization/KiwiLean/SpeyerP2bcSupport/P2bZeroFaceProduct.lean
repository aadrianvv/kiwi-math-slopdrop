module

public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedFaceMatroid
public import Mathlib.Combinatorics.Matroid.Sum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem marked_zero_cell_product (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (F : {G : Set E // C G}) (hF : F∈A) (hle : ∀ G∈A,F.val⊆G.val)
    (Q : Matroid (Option E)) (qG : Q.E=univ)
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A) :
    let S := capMarkMatroid N C cut
    let X := markedOldSet F.val
    ∃ (R : Matroid (Option E)) (dis : Disjoint (S ↾ X).E R.E),
      Q=(S ↾ X).disjointSum R dis ∧ R.E=(S ／ X).E ∧
      ∀ D, R.IsBase D ↔ (S ／ X).IsBase D ∧
        ∀ G∈A, (S ／ X).IsBasis (D∩(markedOldSet G.val\X)) (markedOldSet G.val\X) := by
  classical
  let S := capMarkMatroid N C cut
  let X := markedOldSet F.val
  change ∃ (R : Matroid (Option E)) (dis : Disjoint (S ↾ X).E R.E), _
  have gr : S.E=univ := capMarkMatroid_ground _ _ _
  let fi : Fintype A := Fintype.ofFinite _
  let Z (G : A) := markedOldSet G.val.val\X
  have zg (G : A) : Z G⊆(S ／ X).E := by
    rw [contract_ground,gr]
    exact sdiff_subset_sdiff_left (subset_univ _)
  have K (B : Set (Option E)) :=
    marked_zero_cell_least_basis N C cut hAll A hA F hF hle Q hQ B
  obtain ⟨B,hB⟩ := Q.exists_isBase
  have H := (K B).mp hB
  obtain ⟨R,hr,hrB⟩ := rankSaturated_face_model (S ／ X) Z zg (B\X) H.2.1
    (fun G=>H.2.2 G.val G.property)
  have eR : R.E=Xᶜ := by rw [hr,contract_ground,gr,compl_eq_univ_sdiff]
  have dis : Disjoint (S ↾ X).E R.E := by rw [restrict_ground_eq,eR]; exact disjoint_compl_right
  have he (D : Set (Option E)) : R.IsBase D ↔ (S ／ X).IsBase D ∧
      ∀ G∈A, (S ／ X).IsBasis (D∩(markedOldSet G.val\X)) (markedOldSet G.val\X) := by
    rw [hrB]
    exact and_congr_right (fun _=>⟨fun h G hG=>h ⟨G,hG⟩,fun h G=>h G.val G.property⟩)
  refine ⟨R,dis,?_ ,hr,he⟩
  apply Matroid.ext_isBase
  · rw [qG,disjointSum_ground_eq,restrict_ground_eq,eR,union_compl_self]
  · intro U _
    rw [disjointSum_isBase_iff,restrict_ground_eq,eR,union_compl_self,he]
    simp only [subset_univ, and_true]
    have H' : U∩Xᶜ=U\X := rfl
    rw [H']
    exact K U

#print axioms marked_zero_cell_product
end KiwiLean.Speyer.Structure.Penultimate
