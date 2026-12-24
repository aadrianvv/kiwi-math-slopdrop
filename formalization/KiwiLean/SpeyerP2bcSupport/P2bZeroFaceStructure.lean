module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorActiveLattice
public import KiwiLean.SpeyerP2bcSupport.P2bZeroInterfaceDecompose

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
def markedOldSet (F : Set E) : Set (Option E) := insert none (Option.some '' F)

theorem freeMarked_zero_label_value (N : Matroid E) {y : Option E→ℝ}
    (hy : y∈matroidBasePolytope (freeMarked N)) :
    capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) univ=0 := by
  obtain ⟨_,_,_,ht⟩ := freeMarked_point_conditions N y hy
  unfold capValue
  linarith

theorem marked_zero_cell_base_iff (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (Q : Matroid (Option E))
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A)
    (B : Set (Option E)) :
    Q.IsBase B ↔ (capMarkMatroid N C cut).IsBase B ∧
      ∀ F∈A,(capMarkMatroid N C cut).IsBasis (B∩markedOldSet F.val) (markedOldSet F.val) := by
  classical
  let S := capMarkMatroid N C cut
  let T := freeMarked N
  let L := fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val
  let y := baseVector B
  let x (i : E) := y (some i)
  let p := y none
  let v (X : Set E) := capValue (zRank N) (subsetMass x) p X
  have eqY : y=withMarkCoordinate x p := by funext j; cases j <;> rfl
  have mr (F : {G : Set E // C G}) : zRank S (markedOldSet F.val)=zRank N F.val := by
    have ep : Option.some ⁻¹' (markedOldSet F.val)=F.val := by
      ext i
      simp [markedOldSet]
    rw [capMarkMatroid_rank,markedRank,ep]
    simp [F.property]
  have hv (F : {G : Set E // C G}) :
      v F.val=(zCard (B∩markedOldSet F.val):ℝ)-zRank N F.val := by
    change capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) F.val=_
    rw [←markedHyperCut_value]
    change subsetMass y (markedOldSet F.val)-(zRank N F.val:ℝ)=_
    exact congrArg (fun z : ℝ => z-(zRank N F.val:ℝ)) (subsetMass_baseVector _ _)
  rw [←baseVector_mem_polytope_iff,hQ]
  change (y∈matroidBasePolytope T ∧ A⊆activeLabels L y) ↔ _
  constructor
  · intro ⟨hy,hA'⟩
    obtain ⟨_,hr,hp,ht⟩ := freeMarked_point_conditions N y hy
    have h₀ : v univ=0 := freeMarked_zero_label_value N hy
    have H := (markedActiveLabel_iff N C ⟨univ,hAll⟩ y).mp (hA' hA)
    have nonpos (F : Set E) (hF : C F) : v F≤0 := h₀ ▸ H F hF
    have hyS : y∈matroidBasePolytope S := eqY ▸
      (zeroCapRegion_iff_specialized_polytope N C cut x p hAll hr hp ht).mp nonpos
    have hB := baseVector_mem_polytope_iff.mp hyS
    refine ⟨hB,?_⟩
    intro F hF
    have hact := (markedActiveLabel_iff N C F y).mp (hA' hF)
    have hf : v F.val=0 := le_antisymm (nonpos _ F.property) (h₀ ▸ hact univ hAll)
    rw [hv] at hf
    apply basis_of_indep_card_eq (hB.indep.inter_right _) inter_subset_right
      (capMarkMatroid_ground N C cut ▸ subset_univ _)
    rw [mr]
    exact_mod_cast sub_eq_zero.mp hf
  · rintro ⟨hB,hsat⟩
    have hyS : y∈matroidBasePolytope S := baseVector_mem_polytope_iff.mpr hB
    have hy := marked_specialized_mem_free N C cut hAll hyS
    obtain ⟨_,hr,hp,ht⟩ := freeMarked_point_conditions N y hy
    have nonpos := (zeroCapRegion_iff_specialized_polytope N C cut x p hAll hr hp ht).mpr (eqY ▸ hyS)
    refine ⟨hy,?_⟩
    intro F hF
    apply (markedActiveLabel_iff N C F y).mpr
    have hf := zRank_eq_zCard_of_basis (hsat F hF)
    rw [mr] at hf
    have v0 : v F.val=0 := by rw [hv,←hf,sub_self]
    intro G hG
    rw [show capValue (zRank N) (subsetMass (fun i=>y (some i))) (y none) F.val=v F.val from rfl,v0]
    exact nonpos G hG

theorem marked_contract_old_rank (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) {F U : Set E} (hF : C F) (hu : U⊆Fᶜ) :
    zRank ((capMarkMatroid N C cut) ／ markedOldSet F) (Option.some '' U) =
      zRank N (F∪U)-zRank N F := by
  let S := capMarkMatroid N C cut
  let X := markedOldSet F
  have hx : X⊆S.E := capMarkMatroid_ground N C cut ▸ subset_univ _
  have hU : Option.some '' U⊆S.E\X := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨capMarkMatroid_ground N C cut ▸ mem_univ _,by simpa [X,markedOldSet] using hu hi⟩
  have K := zRank_contract_add S hx hU
  have HU : Option.some '' U∪X=markedOldSet (F∪U) := by
    ext x; cases x <;> simp [X,markedOldSet,or_comm]
  have mr (F : Set E) (hF : C F) : zRank S (markedOldSet F)=zRank N F := by
    have ep : Option.some ⁻¹' (markedOldSet F)=F := by ext i; simp [markedOldSet]
    rw [capMarkMatroid_rank,markedRank,ep]
    simp [markedOldSet,hF]
  rw [HU,mr _ (cut.up subset_union_left hF),mr _ hF] at K
  change zRank (S ／ X) (Option.some '' U)=_
  omega

theorem marked_zero_cell_least_basis (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (A : Set {G : Set E // C G}) (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (F : {G : Set E // C G}) (hF : F∈A) (hle : ∀ G∈A,F.val⊆G.val)
    (Q : Matroid (Option E))
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A)
    (B : Set (Option E)) :
    let S := capMarkMatroid N C cut
    let X := markedOldSet F.val
    Q.IsBase B ↔
      (S ↾ X).IsBase (B∩X) ∧ (S ／ X).IsBase (B\X) ∧
        ∀ G∈A, (S ／ X).IsBasis ((B\X)∩(markedOldSet G.val\X)) (markedOldSet G.val\X) := by
  let S := capMarkMatroid N C cut
  let X := markedOldSet F.val
  change Q.IsBase B ↔
      (S ↾ X).IsBase (B∩X) ∧ (S ／ X).IsBase (B\X) ∧
        ∀ G∈A, (S ／ X).IsBasis ((B\X)∩(markedOldSet G.val\X)) (markedOldSet G.val\X)
  have gr : S.E=univ := capMarkMatroid_ground _ _ _
  have hx : X⊆S.E := gr ▸ subset_univ _
  have sub (G : {G : Set E // C G}) (hG : G∈A) : X⊆markedOldSet G.val :=
    insert_subset_insert (image_mono (hle G hG))
  rw [marked_zero_cell_base_iff N C cut hAll A hA Q hQ B]
  constructor
  · intro ⟨hb,hk⟩
    have H := (saturated_base_iff_product S hx).mp ⟨hb,hk F hF⟩
    refine ⟨H.1,H.2.1,fun G hG=>?_⟩
    exact (saturated_base_nested_iff_exterior S (sub G hG) (gr ▸ subset_univ _) hb
      (hk F hF)).mp (hk G hG)
  · rintro ⟨hl,hr,hk⟩
    have H := (saturated_base_iff_product S hx).mpr ⟨hl,hr,gr ▸ subset_univ _⟩
    refine ⟨H.1,fun G hG=>?_⟩
    exact (saturated_base_nested_iff_exterior S (sub G hG) (gr ▸ subset_univ _) H.1 H.2).mpr (hk G hG)

#print axioms marked_zero_cell_least_basis
#print axioms marked_contract_old_rank
#print axioms marked_zero_cell_base_iff
end KiwiLean.Speyer.Structure.Penultimate
