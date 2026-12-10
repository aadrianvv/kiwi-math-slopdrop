import KiwiLean.Wave10_3Spread
import KiwiLean.Wave10_3Projection
import KiwiLean.Wave10_3Quadratic

/-! Wave 10.3: one-row vanishing estimates for actual coefficient products. -/
namespace KiwiLean.Wave10_3OneRow
open Finset KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Spread
  KiwiLean.Wave10_3Atoms KiwiLean.Wave10_3Projection KiwiLean.Wave10_3Quadratic
variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F] [DecidableEq F]

/-- Every independent pivot contributes an atom-cap factor. No identical
distribution assumption is needed. -/
theorem one_row_vanishing_rank (g : Coeff V F)
    (w : V → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (wa : ∀ i x, w i x ≤ η) :
    (∑ x : V → F, if mulForm g x = 0 then ∏ i, w i (x i) else 0) ≤
      η ^ Module.finrank F (Submodule.span F (Set.range (mulVar g))) := by
  obtain ⟨S,hS,hs⟩ := exists_pivot_set (F := F) (mulVar g)
  rw [← hs]
  exact linear_zero_upper_bound S (mulVar g) hS w wn wp η ηn wa

omit [Fintype F] [DecidableEq F] in
/-- The linear image of one row is exactly the span of the individual
variable products. -/
theorem mulForm_range_eq_span (g : Coeff V F) :
    (mulFormMapRight g).range = Submodule.span F (Set.range (mulVar g)) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hy
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    exact LinearMap.mem_range.mpr ⟨Pi.single i 1, mulForm_single g i⟩

theorem one_row_vanishing_from_monomial (g : Coeff V F) (S : Finset V) (hS : g S ≠ 0)
    (w : V → F → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η ≤ 1) (wa : ∀ i x, w i x ≤ η) :
    (∑ x : V → F, if mulForm g x = 0 then ∏ i, w i (x i) else 0) ≤
      η ^ (Fintype.card V - S.card) := by
  have H := mulForm_range_finrank_lower g S hS
  rw [mulForm_range_eq_span] at H
  exact (one_row_vanishing_rank g w wn wp η ηn wa).trans (pow_le_pow_of_le_one ηn η1 H)

#print axioms one_row_vanishing_rank
#print axioms one_row_vanishing_from_monomial
end KiwiLean.Wave10_3OneRow
