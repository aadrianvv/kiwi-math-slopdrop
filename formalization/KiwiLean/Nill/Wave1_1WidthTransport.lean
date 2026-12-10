import KiwiLean.Nill.Wave1_1BasisDual
import Mathlib.Algebra.Module.ZLattice.Covolume

open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace KiwiLean.Wave1_1

/-- Every dual vector for the transported basis pulls back to a nonzero dual
vector in the original basis lattice. Thus lower width bounds survive. -/
theorem transport_width_witnesses
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis I ℝ E) (T : E ≃ₗ[ℝ] E) (P : Set E) (p : E) (w : ℝ)
    (hwidth : ∀ u ∈ integerDual (Submodule.span ℤ (Set.range b)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ P, ∃ z ∈ P, w ≤ ⟪u, y - z⟫_ℝ) :
    ∀ u ∈ integerDual (Submodule.span ℤ (Set.range (b.map T))).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ (fun x => T x - p) '' P, ∃ z ∈ (fun x => T x - p) '' P,
        w ≤ ⟪u, y - z⟫_ℝ := by
  intro u hu hu0
  have := FiniteDimensional.complete ℝ E
  let ℓ := (innerSL ℝ u).toLinearMap.comp T.toLinearMap
  let v := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ℓ)
  have hvlin (x : E) : ⟪v, x⟫_ℝ = ⟪u, T x⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    change (InnerProductSpace.toDual ℝ E)
      ((InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ℓ)) x = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hv0 : v ≠ 0 := by
    intro h
    have he := hvlin (T.symm u)
    rw [h, T.apply_symm_apply, inner_zero_left, real_inner_self_eq_norm_sq] at he
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)) he.symm
  have hmap (x : E) (hx : x ∈ Submodule.span ℤ (Set.range b)) :
      T x ∈ Submodule.span ℤ (Set.range (b.map T)) := by
    let f := T.toLinearMap.restrictScalars ℤ
    have hf : f '' (Set.range b) = Set.range (b.map T) := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
    rw [← hf, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hx
  have hv : v ∈ integerDual (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    intro x hx
    rw [hvlin]
    exact hu _ (hmap _ hx)
  obtain ⟨y, hy, z, hz, h⟩ := hwidth v hv hv0
  refine ⟨T y - p, ⟨y, hy, rfl⟩, T z - p, ⟨z, hz, rfl⟩, ?_⟩
  have he : (T y - p) - (T z - p) = T (y-z) := by rw [map_sub]; abel
  rw [he, ← hvlin]
  exact h

#print axioms transport_width_witnesses
end KiwiLean.Wave1_1

