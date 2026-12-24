module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveGenericScore
public import KiwiLean.SpeyerP2bcSupport.P2bChartLocalCounting

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem chart_image_base_iff {n : ℕ} (M : Matroid E) (f : Fin n→E)
    (hf : Function.Injective f) (hr : range f=M.E) (X : Set (Fin n)) :
    (M.comap f).IsBase X ↔ M.IsBase (f '' X) := by
  rw [comap_isBase_iff,image_preimage_eq_of_subset hr.ge,isBasis_ground_iff]
  exact ⟨fun h=>h.1,fun h=>⟨h,hf.injOn,image_subset_iff.mp h.subset_ground⟩⟩

theorem chart_dilworth_eq_comap {n : ℕ} (M : Matroid E) (f : Fin n ↪ E)
    (hr : range f=M.E) (hN : ∀ i∈M.E,M.IsNonloop i)
    (hN' : ∀ i∈(M.comap f).E,(M.comap f).IsNonloop i) :
    diagonalDilworth (M.comap f) hN' = (diagonalDilworth M hN).comap f := by
  apply Matroid.ext_indep
  · rfl
  · intro X _
    rw [diagonalDilworth_indep,comap_indep_iff,diagonalDilworth_indep]
    have H := diagonalIndep_restrict_chart M (Subset.rfl : M.E⊆M.E) f hr X
    rw [restrict_ground_eq_self] at H
    exact H.trans ⟨fun h=>⟨h,f.injective.injOn⟩,fun h=>h.1⟩

omit [Fintype E] in
theorem chart_image_circuit_iff {F : Type*} (M : Matroid E) (f : F→E)
    (hf : Function.Injective f) (C : Set F) :
    (M.comap f).IsCircuit C ↔ M.IsCircuit (f '' C) := by
  constructor
  · intro h
    rw [isCircuit_iff_minimal_not_indep (image_subset_iff.mpr h.subset_ground)]
    rw [isCircuit_iff_minimal_not_indep h.subset_ground] at h
    refine ⟨fun hI=>h.1 (comap_indep_iff.mpr ⟨hI,hf.injOn⟩),?_⟩
    intro W hWN hW
    let V := f ⁻¹' W
    have H : f '' V=W := image_preimage_eq_of_subset (hW.trans (image_subset_range _ _))
    have L : V⊆C := by
      intro i hi
      obtain ⟨j,hj,e⟩ := hW hi
      exact hf e ▸ hj
    have N : ¬(M.comap f).Indep V := fun hi=>hWN (H ▸ (comap_indep_iff.mp hi).1)
    rw [←H]
    exact image_mono (h.2 N L)
  · intro h
    have G : C⊆(M.comap f).E := image_subset_iff.mp h.subset_ground
    rw [isCircuit_iff_minimal_not_indep G]
    rw [isCircuit_iff_minimal_not_indep h.subset_ground] at h
    refine ⟨fun hI=>h.1 (comap_indep_iff.mp hI).1,?_⟩
    intro X hn hX
    have he := h.2 (fun hI=>hn (comap_indep_iff.mpr ⟨hI,hf.injOn⟩)) (image_mono hX)
    intro i hi
    obtain ⟨j,hj,e⟩ := he (mem_image_of_mem f hi)
    exact hf e ▸ hj

omit [Fintype E] in
theorem chart_fundCircuit_image {n : ℕ} (D : Matroid E) (f : Fin n→E)
    (hf : Function.Injective f) {B : Set (Fin n)} (hB : (D.comap f).IsBase B)
    {i : Fin n} (hg : i∈(D.comap f).E) (hi : i∉B) :
    f '' (D.comap f).fundCircuit i B = D.fundCircuit (f i) (f '' B) := by
  have H := (chart_image_circuit_iff D f hf _).mp (hB.fundCircuit_isCircuit hg hi)
  have C : f '' (D.comap f).fundCircuit i B ⊆ insert (f i) (f '' B) := by
    rw [←image_insert_eq]
    exact image_mono ((D.comap f).fundCircuit_subset_insert i B)
  exact H.eq_fundCircuit_of_subset (comap_indep_iff.mp hB.indep).1 C

omit [Fintype E] in
theorem chart_circuitDecomposition_iff {n : ℕ} (M : Matroid E) (f : Fin n→E)
    (hf : Function.Injective f) {C A : Set (Fin n)} (hA : A⊆C) :
    circuitDecomposition (M.comap f) C A ↔ circuitDecomposition M (f '' C) (f '' A) := by
  unfold circuitDecomposition
  have e : f '' (C\A) = (f '' C)\(f '' A) := Set.image_sdiff hf _ _
  rw [comap_isBasis_iff,comap_isBasis_iff,e]
  exact ⟨fun h=>⟨h.1.1,h.2.1⟩,fun h=>⟨⟨h.1,hf.injOn,hA⟩,⟨h.2,hf.injOn,sdiff_subset⟩⟩⟩

theorem chart_initialDecomposition_image {n : ℕ} (M : Matroid E) (f : Fin n→E)
    (hf : Function.Injective f) (w : E→ℝ) (hw : Function.Injective (baseScore w))
    (C : Set (Fin n)) (hc : ∃ U,circuitDecomposition (M.comap f) C U) :
    f '' initialDecomposition (M.comap f) (baseScore (w ∘ f)) C =
      initialDecomposition M (baseScore w) (f '' C) := by
  let A := initialDecomposition (M.comap f) (baseScore (w ∘ f)) C
  have H := initialDecomposition_spec (M.comap f) (baseScore (w ∘ f)) hc
  change circuitDecomposition (M.comap f) C A ∧ _ at H
  have K := (chart_circuitDecomposition_iff M f hf H.1.1.subset).mp H.1
  symm
  apply initialDecomposition_unique M _ hw K
  intro U hu
  let V := f ⁻¹' U
  have E' : f '' V=U := image_preimage_eq_of_subset (hu.1.subset.trans (image_subset_range _ _))
  have Vsub : V⊆C := by
    intro i hi
    obtain ⟨j,hj,e⟩ := hu.1.subset hi
    exact hf e ▸ hj
  have N : circuitDecomposition (M.comap f) C V :=
    (chart_circuitDecomposition_iff M f hf Vsub).mpr (E'.symm ▸ hu)
  have O := H.2 V N
  change baseScore (w ∘ f) V≤baseScore (w ∘ f) A at O
  rw [baseScore_chart_eq_image f hf w V,baseScore_chart_eq_image f hf w A,E'] at O
  exact O

#print axioms chart_initialDecomposition_image
end KiwiLean.Speyer.Structure.Cells
