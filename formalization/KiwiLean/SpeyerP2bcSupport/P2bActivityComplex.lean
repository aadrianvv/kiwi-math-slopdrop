module

public import KiwiLean.SpeyerP2bcSupport.P2bDilworthComponents

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

def circuitDecomposition (M : Matroid E) (C A : Set E) : Prop :=
  M.IsBasis A C ∧ M.IsBasis (C\A) C

theorem circuitDecomposition_nonempty (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {C : Set E} (hC : (diagonalDilworth M hNL).IsCircuit C) :
    ∃ A, circuitDecomposition M C A := by
  obtain ⟨A,B,hA,hB,hd,hAB⟩ := diagonal_circuit_splits_into_bases M hNL hC
  refine ⟨A,hA,?_⟩
  nth_rw 1 [←hAB]
  rw [union_sdiff_cancel_left hd.inter_eq.subset]
  exact hB

theorem exists_activity_maximum (M : Matroid E) (weight : Set E→ℝ) {C : Set E}
    (hC : ∃ A, circuitDecomposition M C A) :
    ∃ A, circuitDecomposition M C A ∧ ∀ S, circuitDecomposition M C S → weight S≤weight A := by
  let : Fintype (Set E) := Fintype.ofFinite _
  let F : Finset (Set E) := Finset.univ.filter (circuitDecomposition M C)
  obtain ⟨e,he⟩ := hC
  have hf : F.Nonempty := ⟨e,by simp [F,he]⟩
  obtain ⟨A,hA,ha⟩ := Finset.exists_max_image F weight hf
  exact ⟨A,(Finset.mem_filter.mp hA).2,fun S hS=>ha S (by simp [F,hS])⟩

noncomputable def initialDecomposition (M : Matroid E) (weight : Set E→ℝ) (C : Set E) : Set E :=
  if h : ∃ A, circuitDecomposition M C A then (exists_activity_maximum M weight h).choose else ∅

theorem initialDecomposition_spec (M : Matroid E) (weight : Set E→ℝ) {C : Set E}
    (h : ∃ A, circuitDecomposition M C A) :
    circuitDecomposition M C (initialDecomposition M weight C) ∧
      ∀ S, circuitDecomposition M C S→weight S≤weight (initialDecomposition M weight C) := by
  rw [initialDecomposition,dite_eq_left h]
  exact (exists_activity_maximum M weight h).choose_spec

theorem initialDecomposition_unique (M : Matroid E) (weight : Set E→ℝ) (hw : Function.Injective weight)
    {C A : Set E} (hA : circuitDecomposition M C A)
    (hmax : ∀ S, circuitDecomposition M C S→weight S≤weight A) :
    initialDecomposition M weight C=A := by
  have H := initialDecomposition_spec M weight ⟨A,hA⟩
  exact hw (le_antisymm (hmax _ H.1) (H.2 _ hA))

/-- The diagonal external activity facet: true names x, false names y. -/
noncomputable def activityFacet (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (weight : Set E→ℝ) (B : Set E) : Set (Bool×E) :=
  {p | p.2∈M.E ∧ (p.2∈B ∨ (p.1=true ↔ p.2∈initialDecomposition M weight
    ((diagonalDilworth M hNL).fundCircuit p.2 B)))}

def activityFace (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (weight : Set E→ℝ) (F : Set (Bool×E)) : Prop :=
  ∃ B, (diagonalDilworth M hNL).IsBase B ∧ F⊆activityFacet M hNL weight B

theorem activity_fundamental_decomposes (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (weight : Set E→ℝ) {B : Set E} (hB : (diagonalDilworth M hNL).IsBase B)
    {e : E} (he : e∈M.E) (hn : e∉B) :
    let C := (diagonalDilworth M hNL).fundCircuit e B
    circuitDecomposition M C (initialDecomposition M weight C) := by
  have hC := hB.fundCircuit_isCircuit he hn
  exact (initialDecomposition_spec M weight (circuitDecomposition_nonempty M hNL hC)).1

theorem activity_facet_both_iff (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (weight : Set E→ℝ) {B : Set E} (hB : (diagonalDilworth M hNL).IsBase B) (e : E) :
    (true,e)∈activityFacet M hNL weight B ∧ (false,e)∈activityFacet M hNL weight B ↔ e∈B := by
  have hs : B⊆M.E := hB.subset_ground
  simp only [activityFacet,mem_ofPred_eq,Bool.false_eq_true,true_iff,false_iff]
  tauto

theorem activity_face_both_iff (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (weight : Set E→ℝ) (I : Set E) :
    activityFace M hNL weight (univ ×ˢ I) ↔ (diagonalDilworth M hNL).Indep I := by
  constructor
  · rintro ⟨B,hB,hF⟩
    apply hB.indep.subset
    intro e he
    exact (activity_facet_both_iff M hNL weight hB e).mp
      ⟨hF ⟨mem_univ true,he⟩,hF ⟨mem_univ false,he⟩⟩
  · intro hI
    obtain ⟨B,hB,hIB⟩ := hI.exists_isBase_superset
    refine ⟨B,hB,?_⟩
    rintro ⟨b,e⟩ h
    have he := hIB h.2
    exact ⟨hB.subset_ground he,Or.inl he⟩

#print axioms activity_face_both_iff
end KiwiLean.Speyer.Structure.Penultimate
