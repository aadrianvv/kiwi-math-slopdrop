import KiwiLean.Nill.Wave1_1ActualToric

open Set
namespace KiwiLean.Wave1_1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A proper interval in the actual face lattice begins with a cover.
The cover can be chosen inside the interval even at the empty face. -/
theorem exposed_interval_first_step {S F G : Set E} (hS : S.Finite)
    (hF : IsExposed ℝ (convexHull ℝ S) F)
    (hG : IsExposed ℝ (convexHull ℝ S) G) (hFG : F ⊂ G) :
    ∃ H : Set E, IsExposed ℝ (convexHull ℝ S) H ∧ F ⊂ H ∧ H ⊆ G ∧
      exposedFaceRank F+1 = exposedFaceRank H := by
  classical
  let good (n : ℕ) := ∃ H : Set E, IsExposed ℝ (convexHull ℝ S) H ∧
    F ⊂ H ∧ H ⊆ G ∧ exposedFaceRank H = n
  have hex : ∃ n, good n := ⟨_,G,hG,hFG,subset_rfl,rfl⟩
  obtain ⟨H,hH,hFH,hHG,hr⟩ := Nat.find_spec hex
  refine ⟨H,hH,hFH,hHG,?_⟩
  have hc : ¬ ∃ V : Set E, IsExposed ℝ (convexHull ℝ S) V ∧ F ⊂ V ∧ V ⊂ H := by
    rintro ⟨V,hV,hFV,hVH⟩
    have hl := exposedFaceRank_strict hV hH hVH
    have hh : good (exposedFaceRank V) :=
      ⟨V,hV,hFV,(le_of_lt hVH).trans hHG,rfl⟩
    exact (not_le_of_gt (hr ▸ hl)) (Nat.find_min' hex hh)
  let : Fintype S := hS.fintype
  let v : S → E := Subtype.val
  have he : range v = S := Subtype.range_coe
  exact exposed_full_cover_rank v (he.symm ▸ hF) (he.symm ▸ hH) hFH (he.symm ▸ hc)

/-- A proper interval ends with a cover as well. -/
theorem exposed_interval_last_step {S F G : Set E} (hS : S.Finite)
    (hF : IsExposed ℝ (convexHull ℝ S) F)
    (hG : IsExposed ℝ (convexHull ℝ S) G) (hFG : F ⊂ G) :
    ∃ H : Set E, IsExposed ℝ (convexHull ℝ S) H ∧ F ⊆ H ∧ H ⊂ G ∧
      exposedFaceRank H+1 = exposedFaceRank G := by
  classical
  let good (n : ℕ) := ∃ H : Set E, IsExposed ℝ (convexHull ℝ S) H ∧
    F ⊆ H ∧ H ⊂ G ∧ exposedFaceRank G - exposedFaceRank H = n
  have hex : ∃ n, good n := ⟨_,F,hF,subset_rfl,hFG,rfl⟩
  obtain ⟨H,hH,hFH,hHG,hr⟩ := Nat.find_spec hex
  refine ⟨H,hH,hFH,hHG,?_⟩
  have hc : ¬ ∃ V : Set E, IsExposed ℝ (convexHull ℝ S) V ∧ H ⊂ V ∧ V ⊂ G := by
    rintro ⟨V,hV,hHV,hVG⟩
    have hl := exposedFaceRank_strict hH hV hHV
    have hg := exposedFaceRank_strict hV hG hVG
    have hh : good (exposedFaceRank G - exposedFaceRank V) :=
      ⟨V,hV,hFH.trans (le_of_lt hHV),hVG,rfl⟩
    have H := Nat.find_min' hex hh
    omega
  let : Fintype S := hS.fintype
  let v : S → E := Subtype.val
  have he : range v = S := Subtype.range_coe
  exact exposed_full_cover_rank v (he.symm ▸ hH) (he.symm ▸ hG) hHG (he.symm ▸ hc)

noncomputable def dualFaceCovers (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : Finset (exposedFaceSet P) :=
  open Classical in (dualFaceBelow P F).filter (fun G => exposedFaceRank (F : Set E) + 1 = exposedFaceRank (G : Set E))

theorem dualFaceCovers_step (P : Set E) [Fintype (exposedFaceSet P)]
    {F G : exposedFaceSet P} (h : G ∈ dualFaceCovers P F) :
    dualFaceRank P G+1 = dualFaceRank P F := by
  classical
  have hr := (Finset.mem_filter.mp h).2
  have hB := exposedFaceRank_le_top G.property
  unfold dualFaceRank
  omega

theorem dualFaceCovers_extend {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    (F G : exposedFaceSet (convexHull ℝ S))
    (h : G ∈ dualFaceBelow (convexHull ℝ S) F) :
    ∃ H ∈ dualFaceCovers (convexHull ℝ S) F,
      G ∈ insert H (dualFaceBelow (convexHull ℝ S) H) := by
  classical
  obtain ⟨H,hH,hFH,hHG,hr⟩ := exposed_interval_first_step hS F.property G.property
    (Finset.mem_filter.mp h).2
  refine ⟨⟨H,hH⟩,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hFH⟩,hr⟩,?_⟩
  by_cases he : H = (G : Set E)
  · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext he.symm))
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ssubset_iff_subset_ne.mpr ⟨hHG,he⟩⟩)

#print axioms exposed_interval_first_step
#print axioms dualFaceCovers_extend
end KiwiLean.Wave1_1
