module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveCircuits

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem diagonalDilworth_restrict (M : Matroid E) {F : Set E} (hF : F⊆M.E)
    (hNL : ∀ e∈M.E,M.IsNonloop e)
    (hFNL : ∀ e∈(M ↾ F).E,(M ↾ F).IsNonloop e) :
    (diagonalDilworth M hNL) ↾ F = diagonalDilworth (M ↾ F) hFNL := by
  refine Matroid.ext_indep (M₁ := ((diagonalDilworth M hNL) ↾ F)) (M₂ := diagonalDilworth (M ↾ F) hFNL) rfl ?_
  intro I _
  rw [restrict_indep_iff,diagonalDilworth_indep,diagonalDilworth_indep]
  constructor
  · rintro ⟨hI,hIF⟩
    exact ⟨hIF,fun X hX hn => by
      simpa only [zRank,restrict_eRk_eq _ (hX.trans hIF)] using hI.2 X hX hn⟩
  · intro hI
    refine ⟨⟨hI.1.trans hF,fun X hX hn=>?_⟩,hI.1⟩
    have hXF : X⊆F := hX.trans hI.1
    simpa only [zRank,restrict_eRk_eq _ hXF] using hI.2 X hX hn

omit [Finite E] in
theorem coloop_reserve_base_iff (D : Matroid E) {F B : Set E} (hF : F⊆D.E)
    (hco : D.E\F ⊆ D.coloops) (hBG : B⊆D.E) :
    D.IsBase B ↔ (D ↾ F).IsBase (B∩F) ∧ D.E\F⊆B := by
  have C : (D.E\F)∪F=D.E := sdiff_union_of_subset hF
  constructor
  · intro hB
    have hcoB : D.E\F⊆B := fun _ hx => IsColoop.mem_of_isBase (hco hx) hB
    refine ⟨?_,hcoB⟩
    rw [isBase_restrict_iff hF,isBasis_iff hF]
    refine ⟨hB.indep.inter_right F,inter_subset_right,?_⟩
    intro I hI hBI hIF
    have hi := (D.union_indep_iff_indep_of_subset_coloops hco).2 hI
    have Hb : B⊆I∪(D.E\F) := by
      intro e he
      by_cases h : e∈F
      · exact Or.inl (hBI ⟨he,h⟩)
      · exact Or.inr ⟨hB.subset_ground he,h⟩
    have eq := hB.eq_of_subset_indep hi Hb
    apply Subset.antisymm hBI
    intro x hx
    refine ⟨?_,hIF hx⟩
    rw [eq]
    exact Or.inl hx
  · rintro ⟨hB,hcoB⟩
    rw [isBase_restrict_iff hF] at hB
    have eq : B∩F∪(D.E\F)=B := by
      apply Subset.antisymm (union_subset inter_subset_left hcoB)
      intro x hx
      by_cases h : x∈F
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hBG hx,h⟩
    rw [←eq,isBase_iff_indep_closure_eq]
    refine ⟨(D.union_indep_iff_indep_of_subset_coloops hco).2 hB.indep,?_⟩
    rw [D.closure_union_eq_of_subset_coloops _ hco,hB.closure_eq_closure]
    apply Subset.antisymm (union_subset (D.closure_subset_ground _) sdiff_subset)
    apply C.ge.trans
    exact union_subset (fun x hx=>Or.inr hx) (fun x hx=>Or.inl (D.subset_closure _ hF hx))

#print axioms diagonalDilworth_restrict
#print axioms coloop_reserve_base_iff
end KiwiLean.Speyer.Structure.Cells
