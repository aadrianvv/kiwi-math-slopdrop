import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

namespace KiwiLean.Wave1_1

/-- The height-zero part of a spanning lattice spans the real height-zero
hyperplane if height is integral and the lattice has a height-one element. -/
theorem primitive_slice_span
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : AddSubgroup E) (f : E →ₗ[ℝ] ℝ) {a : E}
    (ha : a ∈ L) (hfa : f a = 1)
    (hint : ∀ x ∈ L, ∃ m : ℤ, f x = m)
    (hspan : Submodule.span ℝ (L : Set E) = ⊤) :
    Submodule.span ℝ {x : LinearMap.ker f | (x : E) ∈ L} = ⊤ := by
  let r : E →ₗ[ℝ] E := LinearMap.id - f.smulRight a
  have hr (x : E) : r x = x - f x • a := rfl
  have hk (x : E) : r x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hr, map_sub, map_smul, smul_eq_mul, hfa, mul_one, sub_self]
  let p := r.codRestrict (LinearMap.ker f) hk
  have hp (x : E) : (p x : E) = r x := rfl
  have hp_surj : Function.Surjective p := by
    intro y
    refine ⟨y, Subtype.ext ?_⟩
    have hy : f y = 0 := y.property
    rw [hp, hr, hy, zero_smul, sub_zero]
  have hsub : p '' (L : Set E) ⊆ {x : LinearMap.ker f | (x : E) ∈ L} := by
    rintro _ ⟨x, hx, rfl⟩
    change (p x : E) ∈ L
    obtain ⟨m, hm⟩ := hint x hx
    rw [hp, hr, hm, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hx (L.zsmul_mem ha m)
  have ht := Submodule.span_mono (R := ℝ) hsub
  rw [← Submodule.map_span, hspan, Submodule.map_top,
    LinearMap.range_eq_top.mpr hp_surj] at ht
  exact top_le_iff.mp ht


/-- Any surjective linear map sends a spanning set to a spanning set. -/
theorem span_top_of_linear_image
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Function.Surjective f) {S : Set E} {T : Set F}
    (hS : Submodule.span ℝ S = ⊤) (hST : f '' S ⊆ T) :
    Submodule.span ℝ T = ⊤ := by
  have ht := Submodule.span_mono (R := ℝ) hST
  rw [← Submodule.map_span, hS, Submodule.map_top,
    LinearMap.range_eq_top.mpr hf] at ht
  exact top_le_iff.mp ht

#print axioms primitive_slice_span
end KiwiLean.Wave1_1

