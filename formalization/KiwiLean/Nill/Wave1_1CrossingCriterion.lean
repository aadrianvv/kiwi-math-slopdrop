import KiwiLean.Nill.Wave1_1SliceFaces

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

omit [FiniteDimensional ℝ E] in
theorem activeFace_direction_step (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x z : E} (hx : x ∈ halfspacePolytope l b)
    (hz : z ∈ vectorSpan ℝ (activeFace l b (halfspacePolytope l b) x)) :
    ∃ t : ℝ, 0 < t ∧ x+t • z ∈ activeFace l b (halfspacePolytope l b) x := by
  have hP : halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} =
      halfspacePolytope l b := by simp
  have H := activeFace_vectorSpan_section l b (0 : E →ₗ[ℝ] ℝ) 0
      (show x ∈ halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} from ⟨hx,rfl⟩)
  rw [hP] at H
  rw [H] at hz
  have E := activeFace_can_step l b (0 : E →ₗ[ℝ] ℝ) 0 ⟨hx,rfl⟩ (by simp)
    (fun i hi => (Submodule.mem_iInf _).mp hz.1 ⟨i,hi⟩)
  rw [hP] at E
  exact E

/-- A nonconstant height meets the relative interior of an exposed face
exactly at the heights strictly between two values assumed on that face. -/
theorem crossing_face_iff_strict_between (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {F : Set E}
    (hF : IsExposed ℝ (halfspacePolytope l b) F) (hn : F.Nonempty)
    (htrans : ∃ z ∈ vectorSpan ℝ F, f z ≠ 0) :
    F ∈ sectionCrossingFaces l b f c ↔ ∃ u ∈ F, ∃ v ∈ F, f u < c ∧ c < f v := by
  have hP : halfspacePolytope l b = halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} := by simp
  constructor
  · rintro ⟨x,hx,hEq⟩
    obtain ⟨z,hz,hfz⟩ := htrans
    rw [hEq] at hz
    obtain ⟨t,ht,htF⟩ := activeFace_direction_step l b hx.1 hz
    obtain ⟨s,hs,hsF⟩ := activeFace_direction_step l b hx.1 ((vectorSpan ℝ _).neg_mem hz)
    have ht' : f (x+t • z) = c + t*f z := by
      rw [map_add,map_smul,smul_eq_mul,show f x=c from hx.2]
    have hs' : f (x+s • (-z)) = c - s*f z := by
      rw [map_add,map_smul,map_neg,smul_eq_mul,mul_neg,sub_eq_add_neg,show f x=c from hx.2]
    rcases lt_or_gt_of_ne hfz with h | h
    · exact ⟨x+t • z,hEq ▸ htF,x+s • (-z),hEq ▸ hsF,
        by rw [ht']; linarith [mul_neg_of_pos_of_neg ht h],
        by rw [hs']; linarith [mul_neg_of_pos_of_neg hs h]⟩
    · exact ⟨x+s • (-z),hEq ▸ hsF,x+t • z,hEq ▸ htF,
        by rw [hs']; linarith [mul_pos hs h],
        by rw [ht']; linarith [mul_pos ht h]⟩
  · rintro ⟨u,hu,v,hv,hlo,hhi⟩
    obtain ⟨g,d,_,hGe⟩ := exposed_normal_form hF hn
    have hPconv : Convex ℝ (halfspacePolytope l b) := by
      rw [show halfspacePolytope l b = ⋂ i, {x | l i x ≤ b i} by ext x; simp [halfspacePolytope]]
      exact convex_iInter (fun i => convex_halfSpace_le (l i).isLinear _)
    have hfconv : Convex ℝ F := hGe ▸ hPconv.inter (convex_hyperplane g.toLinearMap.isLinear _)
    obtain ⟨x,hx,hxC,hdet⟩ := exactly_tight_point_at_intermediate_height l b f hfconv
      (fun x hx => hF.subset hx) hu hv hlo hhi
    refine ⟨x,⟨hF.subset hx,hxC⟩,?_⟩
    apply Subset.antisymm
    · exact fun z hz => ⟨hF.subset hz,fun i hi => hdet i hi z hz⟩
    · exact activeFace_minimal_in_section l b hbounded 0 0 hP hF hx

#print axioms activeFace_direction_step
#print axioms crossing_face_iff_strict_between
end KiwiLean.Wave1_1
