import KiwiLean.Nill.Wave1_1EulerPolytope

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- The first-order feasible directions at a polytope point are exactly
the directions weakly decreasing its active inequalities. Nonactive
inequalities remain strictly inactive for a sufficiently short step. -/
theorem tangent_cone_exact_step (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x z : E} (hx : x ∈ halfspacePolytope l b)
    (hz : ∀ i, l i x = b i → l i z ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • z ∈ halfspacePolytope l b ∧
      ∀ i, l i (x + ε • z) = b i ↔ l i x = b i ∧ l i z = 0 := by
  classical
  let N := Finset.univ.filter (fun i => l i x < b i)
  let r (i : I) := (b i - l i x) / (|l i z|+1)
  obtain ⟨ε,hε,hbound⟩ := small_positive_step N r (fun i hi =>
    div_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (by positivity))
  have he (i : I) : l i (x+ε • z) = l i x + ε*l i z := by simp
  have hs (i : I) (hi : l i x < b i) : l i (x+ε • z) < b i := by
    rw [he]
    have H := (le_div_iff₀ (show 0 < |l i z|+1 by positivity)).mp
      (hbound i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have H' := mul_le_mul_of_nonneg_left (le_abs_self (l i z)) hε.le
    nlinarith
  refine ⟨ε,hε,fun i => ?_,fun i => ?_⟩
  · rcases (hx i).lt_or_eq with hi | hi
    · exact (hs i hi).le
    · rw [he,hi]
      linarith [mul_nonpos_of_nonneg_of_nonpos hε.le (hz i hi)]
  · rcases (hx i).lt_or_eq with hi | hi
    · exact ⟨fun h => (hs i hi).ne h |>.elim,fun h => (hi.ne h.1).elim⟩
    · rw [he,hi]
      exact ⟨fun H => ⟨rfl,(mul_eq_zero.mp (by linarith : ε*l i z=0)).resolve_left hε.ne'⟩,
        fun ⟨_,H⟩ => by rw [H,mul_zero,add_zero]⟩

/-- A support presentation of every nonempty exposed face using exactly
the inequalities tight throughout that face. -/
theorem exposed_face_signature_representation [FiniteDimensional ℝ E]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {F : Set E} (hF : IsExposed ℝ (halfspacePolytope l b) F) (hn : F.Nonempty) :
    F = {x ∈ halfspacePolytope l b | ∀ i, (∀ y ∈ F, l i y = b i) → l i x = b i} := by
  have hP : halfspacePolytope l b = halfspacePolytope l b ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} := by simp
  obtain ⟨y,hy,hE⟩ := exposed_section_active_representation l b hbounded 0 0 hP hF hn
  ext x
  constructor
  · exact fun hx => ⟨hF.subset hx,fun i h => h x hx⟩
  · rintro ⟨hx,he⟩
    rw [hE]
    exact ⟨hx,fun i hi => he i (fun z hz => (hE ▸ hz).2 i hi)⟩

/-- Active signatures are ordered oppositely to their nonempty faces. -/
theorem face_subset_iff_reverse_tight [FiniteDimensional ℝ E]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {F G : Set E} (hF : F ⊆ halfspacePolytope l b) (hG : IsExposed ℝ (halfspacePolytope l b) G)
    (hn : G.Nonempty) :
    F ⊆ G ↔ ∀ i, (∀ x ∈ G, l i x = b i) → ∀ y ∈ F, l i y = b i := by
  constructor
  · exact fun h i hi y hy => hi y (h hy)
  · intro H x hx
    rw [exposed_face_signature_representation l b hbounded hG hn]
    exact ⟨hF hx,fun i hi => H i hi x hx⟩

#print axioms tangent_cone_exact_step
#print axioms exposed_face_signature_representation
end KiwiLean.Wave1_1
