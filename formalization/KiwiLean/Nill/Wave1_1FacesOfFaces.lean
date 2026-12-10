import KiwiLean.Nill.Wave1_1ExposedFace

open Set
open scoped BigOperators
namespace KiwiLean.Wave1_1

private theorem exists_pos_below {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ > (0 : ℝ), ∀ i ∈ s, δ < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨r, hr, hrt⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min r (f a/2), lt_min hr (by have := hf a (Finset.mem_insert_self _ _); positivity), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (min_le_right _ _).trans_lt (by
        have := hf i (Finset.mem_insert_self _ _)
        linarith)
    · exact (min_le_left _ _).trans_lt (hrt i hi)

/-- On any finite vertex set, a sufficiently small perturbation of the primary
support functional by a secondary one exactly implements lexicographic exposure. -/
theorem lexicographic_support_on_vertices
    {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (v : I → E) (f g : E →ₗ[ℝ] ℝ) (b c : ℝ)
    (hf : ∀ i, f (v i) ≤ b)
    (hg : ∀ i, f (v i) = b → g (v i) ≤ c) :
    ∃ ε > (0 : ℝ),
      (∀ i, (f + ε • g) (v i) ≤ b + ε*c) ∧
      ∀ i, (f + ε • g) (v i) = b + ε*c ↔ f (v i) = b ∧ g (v i) = c := by
  classical
  let bad : Finset I := Finset.univ.filter (fun i => f (v i) < b)
  let bound (i : I) := (b - f (v i)) / (|g (v i)-c| + 1)
  obtain ⟨ε, hε, H⟩ := exists_pos_below bad bound (by
    intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    exact div_pos (sub_pos.mpr hb) (by positivity))
  have hlt (i : I) (hi : f (v i) < b) : (f + ε • g) (v i) < b + ε*c := by
    have H₀ := H i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have H₁ : ε * (|g (v i)-c|+1) < b-f (v i) :=
      (lt_div_iff₀ (by positivity)).mp H₀
    have H₂ := mul_le_mul_of_nonneg_left (le_abs_self (g (v i)-c)) hε.le
    change f (v i) + ε * g (v i) < b + ε*c
    nlinarith
  refine ⟨ε, hε, ?_, ?_⟩
  · intro i
    rcases lt_or_eq_of_le (hf i) with h | h
    · exact (hlt i h).le
    · change f (v i) + ε*g (v i) ≤ b + ε*c
      rw [h]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hg i h) hε.le) b
  · intro i
    constructor
    · intro he
      have hbb : f (v i) = b := (hf i).antisymm (le_of_not_gt (fun h => (hlt i h).ne he))
      refine ⟨hbb, ?_⟩
      change f (v i) + ε*g (v i) = b + ε*c at he
      rw [hbb, add_right_inj] at he
      exact mul_left_cancel₀ hε.ne' he
    · rintro ⟨hbb,hcc⟩
      change f (v i) + ε*g (v i) = b + ε*c
      rw [hbb,hcc]

/-- A face exposed inside an exposed face of a finite-vertex convex polytope
is already exposed in the ambient polytope. -/
theorem exposed_face_of_exposed_face
    {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (v : I → E) (f g : E →ₗ[ℝ] ℝ) (b c : ℝ)
    (hf : ∀ i, f (v i) ≤ b)
    (hg : ∀ i, f (v i) = b → g (v i) ≤ c) :
    ∃ ε > (0 : ℝ),
      (convexHull ℝ (Set.range v) ∩ {x | f x = b}) ∩ {x | g x = c} =
        convexHull ℝ (Set.range v) ∩ {x | (f + ε • g) x = b+ε*c} := by
  obtain ⟨ε, hε, hl, he⟩ := lexicographic_support_on_vertices v f g b c hf hg
  refine ⟨ε, hε, ?_⟩
  rw [← convexHull_exposed_eq _ f b (by rintro _ ⟨i, rfl⟩; exact hf i),
    ← convexHull_exposed_eq _ g c (by rintro _ ⟨⟨i, rfl⟩, h⟩; exact hg i h),
    ← convexHull_exposed_eq _ (f + ε • g) (b+ε*c) (by rintro _ ⟨i, rfl⟩; exact hl i)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨⟨i,rfl⟩, h₁⟩, h₂⟩
    exact ⟨⟨i,rfl⟩,(he i).mpr ⟨h₁,h₂⟩⟩
  · rintro ⟨⟨i,rfl⟩, h⟩
    obtain ⟨h₁,h₂⟩ := (he i).mp h
    exact ⟨⟨⟨i,rfl⟩,h₁⟩,h₂⟩

#print axioms exposed_face_of_exposed_face
end KiwiLean.Wave1_1

