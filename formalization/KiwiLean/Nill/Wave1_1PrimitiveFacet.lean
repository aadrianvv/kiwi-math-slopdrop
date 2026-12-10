import KiwiLean.Nill.Wave1_1FacetNormal
import KiwiLean.Nill.Wave1_1PrimitiveSupport

namespace KiwiLean.Wave1_1

/-- An integral hyperplane basis gives a primitive outward normal in the
ambient lattice, hence a surjective integral height. -/
theorem primitive_normal_of_hyperplane_basis
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (b B : Module.Basis I ℝ E)
    (hB : ∀ i, B i ∈ Submodule.span ℤ (Set.range b)) (j : I)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ i ≠ j, f (B i) = 0) (hj : f (B j) ≠ 0) :
    ∃ (u : E →ₗ[ℝ] ℝ) (q : ℝ), 0 < q ∧ u = q • f ∧
      (∀ x ∈ Submodule.span ℤ (Set.range b), ∃ k : ℤ, u x = k) ∧
      (∀ k : ℤ, ∃ x ∈ Submodule.span ℤ (Set.range b), u x = k) := by
  obtain ⟨g,d,hd,he,hint⟩ := integral_normal_of_hyperplane_basis b B hB j f hf hj
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hnon : g (B j) ≠ 0 := by
    rw [he]
    change d * f (B j) ≠ 0
    exact mul_ne_zero hd.ne' hj
  obtain ⟨u,c,hc,hu,hint',honto⟩ := primitive_support_normal L g hint ⟨B j,hB j,hnon⟩
  refine ⟨u,c*d,mul_pos hc hd,?_,hint',honto⟩
  rw [hu,he,smul_smul]

#print axioms primitive_normal_of_hyperplane_basis
end KiwiLean.Wave1_1

