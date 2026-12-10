import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

open scoped BigOperators Matrix
namespace KiwiLean.Wave1_1

/-- Every determinant of vectors in a basis-generated lattice is integral. -/
theorem lattice_basis_det_int
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (b : Module.Basis I ℝ E) (v : I → E)
    (h : ∀ i, v i ∈ Submodule.span ℤ (Set.range b)) :
    ∃ k : ℤ, b.det v = (k : ℝ) := by
  classical
  have hrep (i j : I) : ∃ z : ℤ, (z : ℝ) = b.repr (v j) i :=
    (b.mem_span_iff_repr_mem ℤ _).mp (h j) i
  choose z hz using hrep
  let M : Matrix I I ℤ := fun i j => z i j
  refine ⟨M.det, ?_⟩
  rw [b.det_apply, Int.cast_det]
  congr 1
  ext i j
  exact (hz i j).symm

/-- A real hyperplane supported by all but one element of an integral real
basis has an outward integer-valued linear functional proportional to its
original normal. -/
theorem integral_normal_of_hyperplane_basis
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (b B : Module.Basis I ℝ E)
    (hB : ∀ i, B i ∈ Submodule.span ℤ (Set.range b)) (j : I)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ i ≠ j, f (B i) = 0) (hj : f (B j) ≠ 0) :
    ∃ (u : E →ₗ[ℝ] ℝ) (q : ℝ), 0 < q ∧ u = q • f ∧
      ∀ x ∈ Submodule.span ℤ (Set.range b), ∃ k : ℤ, u x = k := by
  let u := b.det.toMultilinearMap.toLinearMap B j
  have huInt (x : E) (hx : x ∈ Submodule.span ℤ (Set.range b)) :
      ∃ k : ℤ, u x = k := by
    have H := lattice_basis_det_int b (Function.update B j x) (by
      intro i
      by_cases h : i = j
      · subst i; simpa using hx
      · simpa [Function.update_of_ne h] using hB i)
    exact H
  have huj : u (B j) = b.det B := by
    change b.det (Function.update B j (B j)) = b.det B
    rw [Function.update_eq_self]
  have hne : b.det B ≠ 0 := (b.isUnit_det B).ne_zero
  let q : ℝ := b.det B / f (B j)
  have hq : q ≠ 0 := div_ne_zero hne hj
  have hu : u = q • f := by
    apply B.ext
    intro i
    rcases eq_or_ne i j with rfl | hi
    · rw [huj]
      change b.det B = q * f (B i)
      exact (div_mul_cancel₀ _ hj).symm
    · change b.det (Function.update B j (B i)) = q * f (B i)
      rw [hf i hi, mul_zero]
      exact b.det.map_eq_zero_of_eq _ (by simp [hi]) hi
  rcases lt_or_gt_of_ne hq with hh | hh
  · refine ⟨-u, -q, neg_pos.mpr hh, by ext x; simp [hu], ?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := huInt x hx
    exact ⟨-k, by simp [hk]⟩
  · exact ⟨u,q,hh,hu,huInt⟩

#print axioms integral_normal_of_hyperplane_basis
end KiwiLean.Wave1_1

