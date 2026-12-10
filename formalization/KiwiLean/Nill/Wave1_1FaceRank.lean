import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Exposed

open Set
namespace KiwiLean.Wave1_1

/-- Dimension strictly drops on every nonempty proper exposed face. -/
theorem exposed_face_dimension_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hF : IsExposed ℝ P F) (hFn : F.Nonempty) (hFP : F ≠ P) :
    Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ P) := by
  obtain ⟨f,hE⟩ := hF hFn
  obtain ⟨a,ha⟩ := hFn
  let B := f a
  have H : a ∈ P ∧ ∀ y ∈ P, f y ≤ f a := by
    rw [hE] at ha
    exact ha
  have hEq : F = P ∩ {x | f x = B} := by
    rw [hE]
    ext x
    constructor
    · rintro ⟨hx,hm⟩
      exact ⟨hx, (H.2 x hx).antisymm (hm a H.1)⟩
    · rintro ⟨hx,hxB⟩
      change f x = f a at hxB
      exact ⟨hx, fun y hy => (H.2 y hy).trans_eq hxB.symm⟩
  have hpa : a ∈ P := hF.subset ha
  have haB : f a = B := (show a ∈ P ∩ {x | f x = B} by rwa [← hEq]).2
  have hfker : vectorSpan ℝ F ≤ f.toLinearMap.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hxB : f x = B := (show x ∈ P ∩ {x | f x = B} by rwa [← hEq]).2
    change f (x-a) = 0
    rw [map_sub, hxB, haB, sub_self]
  have hle : vectorSpan ℝ F ≤ vectorSpan ℝ P := vectorSpan_mono ℝ hF.subset
  have hlt : vectorSpan ℝ F < vectorSpan ℝ P := by
    refine lt_of_le_of_ne hle (fun H => ?_)
    apply hFP
    ext x
    constructor
    · intro hx; exact hF.subset hx
    · intro hx
      have hy : x - a ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx hpa
      rw [← H] at hy
      have hz : f (x-a) = 0 := hfker hy
      rw [map_sub, haB, sub_eq_zero] at hz
      rw [hEq]
      exact ⟨hx,hz⟩
  exact Submodule.finrank_lt_finrank_of_lt hlt

#print axioms exposed_face_dimension_lt
end KiwiLean.Wave1_1

