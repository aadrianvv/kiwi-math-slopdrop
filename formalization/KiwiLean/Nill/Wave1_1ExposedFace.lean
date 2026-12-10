import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

open Set
open scoped BigOperators
namespace KiwiLean.Wave1_1
theorem convexHull_exposed_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hf : ∀ x ∈ S, f x ≤ b) :
    convexHull ℝ (S ∩ {x | f x = b}) = convexHull ℝ S ∩ {x | f x = b} := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min
    · exact fun _ hx => ⟨subset_convexHull ℝ S hx.1,hx.2⟩
    · exact (convex_convexHull ℝ S).inter (convex_hyperplane f.isLinear b)
  · rintro x ⟨hx,he⟩
    change f x = b at he
    obtain ⟨I,_,w,z,hw,h1,hz,hx⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hsum : ∑ i, w i * (b-f (z i)) = 0 := by
      have H := congrArg f hx
      simp only [map_sum, map_smul, smul_eq_mul] at H
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, H, he, sub_self]
    have hwt : ∀ i, w i ≠ 0 → f (z i) = b := by
      intro i hi
      have H := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hf _ (hz j))))).mp hsum i (Finset.mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hi)).symm
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      simp [h] at h1
    let q (i : I) := if w i = 0 then z j else z i
    apply mem_convexHull_of_exists_fintype w q hw h1
    · intro i
      by_cases h : w i = 0
      · simpa only [q,ite_eq_left h] using (show z j ∈ S ∩ {x | f x = b} from ⟨hz j,hwt j hj⟩)
      · simpa only [q,ite_eq_right h] using (show z i ∈ S ∩ {x | f x = b} from ⟨hz i,hwt i h⟩)
    · rw [← hx]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i = 0 <;> simp [q,h]

#print axioms convexHull_exposed_eq
end KiwiLean.Wave1_1
