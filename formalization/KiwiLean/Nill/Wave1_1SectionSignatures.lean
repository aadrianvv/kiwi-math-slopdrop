import KiwiLean.Nill.Wave1_1FaceFigure

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An exposed face is determined by active constraints even when the
surrounding halfspace intersection is unbounded. -/
theorem exposed_section_has_exact_active_point
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    {G : Set E} (hG : IsExposed ℝ (halfspacePolytope l b ∩ {x | f x = c}) G) (hn : G.Nonempty) :
    ∃ y ∈ G, G = activeFace l b (halfspacePolytope l b ∩ {x | f x = c}) y := by
  classical
  let P := halfspacePolytope l b
  let D := P ∩ {x | f x = c}
  have hconv : Convex ℝ P := by
    rw [show P = ⋂ i, {x | l i x ≤ b i} by ext x; simp [P,halfspacePolytope]]
    exact convex_iInter (fun i => convex_halfSpace_le (l i).isLinear _)
  obtain ⟨g,d,hg,he⟩ := exposed_normal_form hG hn
  have hGc : Convex ℝ G :=
    he ▸ (hconv.inter (convex_hyperplane f.isLinear _)).inter (convex_hyperplane g.toLinearMap.isLinear _)
  obtain ⟨y,hy,ht⟩ := exists_exactly_tight_point l b hGc hn
    (fun x hx => (hG.subset hx).1) Finset.univ
  refine ⟨y,hy,?_⟩
  apply Subset.antisymm
  · exact fun x hx => ⟨hG.subset hx,fun i hi => ht i (Finset.mem_univ _) hi x hx⟩
  · intro x hx
    by_contra h
    have hyG : g y = d := (he ▸ hy).2
    have hxlt : g x < d := lt_of_le_of_ne (hg x hx.1) (fun hh => h (he ▸ ⟨hx.1,hh⟩))
    have hfd : f (y-x) = 0 := by
      rw [map_sub,show f y=c from (hG.subset hy).2,show f x=c from hx.1.2,sub_self]
    obtain ⟨ε,hε,hM⟩ := activeFace_can_step l b f c (hG.subset hy) hfd
      (fun i hi => by rw [map_sub,hi,hx.2 i hi,sub_self])
    have H := hg _ hM.1
    simp only [map_add,map_smul,map_sub,smul_eq_mul,hyG] at H
    linarith [mul_pos hε (sub_pos.mpr hxlt)]

omit [FiniteDimensional ℝ E] in
/-- In particular, the faces of the tangent face figure are represented
by exact tangent inequalities. -/
theorem faceFigure_exposed_active (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E)
    (W : Submodule ℝ E) {G : Set W}
    (hG : IsExposed ℝ (faceFigure l b x W) G) (hn : G.Nonempty) :
    ∃ z ∈ G, G = activeFace (fun i : ActiveIndex l b x => (l i).comp W.subtype) 0
      (faceFigure l b x W) z :=
  exposed_section_has_exact_active_point _ 0 (tangentHeight l b x W) 1 hG hn

#print axioms faceFigure_exposed_active
end KiwiLean.Wave1_1
