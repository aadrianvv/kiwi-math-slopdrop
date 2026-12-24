import EulerValuationCoordinates
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- Uniform radial lower bound, including polynomials with boundary roots.
Interior roots are excluded by a single smaller circle. -/
theorem polynomial_radial_lower (P : ℂ[X]) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 →
      ‖P.leadingCoeff‖ * (1-‖z‖)^P.natDegree ≤ ‖P.eval z‖ := by
  classical
  let S := (P.roots.toFinset.filter (fun a : ℂ => ‖a‖ < 1)).image norm ∪ {0}
  have hS : S.Nonempty := by
    refine ⟨0, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let m := S.max' hS
  have hm0 : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hm1 : m < 1 := by
    change S.max' hS < 1
    rcases Finset.mem_union.mp (Finset.max'_mem S hS) with h | h
    · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact (Finset.mem_filter.mp ha).2
    · have h0 := Finset.mem_singleton.mp h
      rw [h0]
      exact zero_lt_one
  refine ⟨(m+1)/2, by linarith, by linarith, ?_⟩
  intro z hz hnorm
  have hsep (a : ℂ) (ha : a ∈ P.roots) : 1-‖z‖ ≤ ‖z-a‖ := by
    by_cases h : ‖a‖ < 1
    · have hle : ‖a‖ ≤ m := Finset.le_max' _ _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem norm (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha,h⟩)))
      linarith [norm_sub_norm_le z a]
    · have ha1 : 1 ≤ ‖a‖ := le_of_not_gt h
      have hh := norm_sub_norm_le a z
      rw [norm_sub_rev] at hh
      linarith
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots z,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
  have hprod : ∀ M : Multiset ℂ, (∀ a ∈ M, 1-‖z‖ ≤ ‖z-a‖) →
      (1-‖z‖)^M.card ≤ ‖(M.map (fun x => z-x)).prod‖ := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro; simp
    | cons a M ih =>
      intro h
      rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (by positivity) (norm_nonneg _)
  exact hprod P.roots hsep

#print axioms polynomial_radial_lower
end KiwiLean.P3a
