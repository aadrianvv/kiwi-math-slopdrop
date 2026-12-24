module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalConvex
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*}

theorem tropicalLabel_iff_spanning_sets (M : Matroid E) (w p : E→ℝ) (i : E) :
    i∈tropicalLabel M w p ↔ i∈M.E ∧
      ∀ X⊆M.E, i∈M.closure X → ∃ j∈X, p j+w j≤p i+w i := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro X hx hcl
    by_contra! hJ
    have hsub : X⊆higherCoordinates M w p i := by
      intro j hj
      exact ⟨hx hj,hJ j hj⟩
    exact h.2 (M.closure_subset_closure hsub hcl)
  · rintro ⟨hg,h⟩
    refine ⟨hg,?_⟩
    intro ht
    obtain ⟨j,hj,hj'⟩ := h (higherCoordinates M w p i) (fun _ hJ=>hJ.1) ht
    exact (not_lt_of_ge hj') hj.2

theorem isClosed_tropicalLabel_region [Finite E] (M : Matroid E) (w : E→ℝ) (i : E) :
    IsClosed {p : E→ℝ | i∈tropicalLabel M w p} := by
  let V := {X : Set E // X⊆M.E ∧ i∈M.closure X}
  let H (j : E) : Set (E→ℝ) := {p | p j+w j≤p i+w i}
  have eq : {p : E→ℝ | i∈tropicalLabel M w p} =
      {p : E→ℝ | i∈M.E} ∩ ⋂ X : V, ⋃ j∈X.val,H j := by
    ext p
    simp only [mem_ofPred_eq,tropicalLabel_iff_spanning_sets,mem_inter_iff,mem_iInter,H]
    constructor
    · rintro ⟨hi,h⟩
      exact ⟨hi,fun X=>by simpa using h X.val X.property.1 X.property.2⟩
    · rintro ⟨hi,h⟩
      exact ⟨hi,fun X hx hr=>by simpa using h ⟨X,hx,hr⟩⟩
  rw [eq]
  apply IsClosed.inter
  · by_cases hi : i∈M.E <;> simp [hi,isClosed_univ]
  · apply isClosed_iInter
    intro X
    exact (Set.toFinite X.val).isClosed_biUnion (fun j _=>isClosed_le
      ((continuous_apply j).add continuous_const) ((continuous_apply i).add continuous_const))

theorem isClosed_tropicalFaceRegion [Finite E] (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) :
    IsClosed (tropicalFaceRegion M w₁ w₂ S T) := by
  have E₀ : tropicalFaceRegion M w₁ w₂ S T =
      (⋂ i:S,{p : E→ℝ | i.val∈tropicalLabel M w₁ p}) ∩
      (⋂ i:T,{p : E→ℝ | i.val∈tropicalLabel M w₂ p}) := by
    ext p
    simp only [tropicalFaceRegion,mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall,Set.subset_def]
  rw [E₀]
  exact (isClosed_iInter (fun i : S=>isClosed_tropicalLabel_region M w₁ i.val)).inter
    (isClosed_iInter (fun i : T=>isClosed_tropicalLabel_region M w₂ i.val))

def tropicalFaceBox (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) (o : E) (R : ℝ) :
    Set (E→ℝ) :=
  {p | p∈tropicalFaceRegion M w₁ w₂ S T ∧ p o=0 ∧ ∀ i, p i∈Icc (-R) R}

theorem isCompact_tropicalFaceBox [Finite E] (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) (o : E) (R : ℝ) :
    IsCompact (tropicalFaceBox M w₁ w₂ S T o R) := by
  have eq : tropicalFaceBox M w₁ w₂ S T o R =
      (univ.pi (fun _ : E=>Icc (-R) R)) ∩
        (tropicalFaceRegion M w₁ w₂ S T ∩ {p | p o=0}) := by
    ext p
    simp only [tropicalFaceBox,mem_ofPred_eq,mem_inter_iff,mem_univ_pi]
    tauto
  rw [eq]
  exact (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right
    ((isClosed_tropicalFaceRegion M w₁ w₂ S T).inter (isClosed_eq (continuous_apply o) continuous_const))

#print axioms isCompact_tropicalFaceBox
end KiwiLean.Speyer.Structure.Penultimate
