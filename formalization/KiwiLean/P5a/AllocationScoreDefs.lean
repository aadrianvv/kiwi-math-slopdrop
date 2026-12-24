module

public import KiwiLean.P5a.Graft
public import KiwiLean.P5a.TreeLaw

/-! A deterministic score cap proportional to the number of generations. -/

@[expose] public section

namespace KiwiLean.P5a.Forest

open MeasureTheory

/-- The score available up to depth a under the cap aB. -/
noncomputable def capped (B : ℝ) (a : ℕ) (f : List Tree) : ℝ :=
  min (a * B) (score a f : ℝ)

/-- Expected capped preorder score in m independent trees of height a. -/
noncomputable def expected (B : ℝ) (a m : ℕ) : ℝ :=
  ∫ f, capped B a f ∂(forestLaw (treeLaw a) m).toMeasure

theorem capped_empty {B : ℝ} (hB : 0 ≤ B) (a : ℕ) : capped B a [] = 0 := by
  rw [capped, score_empty, Nat.cast_zero, min_eq_right (by positivity)]

theorem expected_zero {B : ℝ} (hB : 0 ≤ B) (a : ℕ) : expected B a 0 = 0 := by
  simp [expected, PMF.toMeasure_pure, capped_empty hB]

end KiwiLean.P5a.Forest
