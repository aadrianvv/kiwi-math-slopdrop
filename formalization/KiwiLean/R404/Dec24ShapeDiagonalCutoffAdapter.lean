import KiwiLean.R404.Dec24ShapeDiagonalCutoffs
import KiwiLean.R404.Dec24ShapeExactSequence

/-! K1613, §3: an arbitrarily small bound for the explicit diagonal
cutoffs, uniform over each cofinal exact-size sequence after its own
entry threshold, supplies the abstract Fatou test family. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem diagonal_tests_from_cutoff_estimates {lam v : ℝ} (k : ℕ)
    (small : ∀ ε>0, ∃ j : ℕ, ∃ s : ShapeExactSequence lam v, ∀ᶠ i in atTop,
      (∫ μ, Shape.pairEval (shapeDiagonalCutoff k j) μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))))≤ε) :
    ∃ h : ℕ→BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ,
      (∀ j z, 0≤h j z) ∧ (∀ j z, z∈shapeDiagonal k → 1≤h j z) ∧
      ∀ j, ∃ s : ShapeExactSequence lam v, ∀ᶠ i in atTop,
        (∫ μ, Shape.pairEval (h j) μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))))≤1/((j:ℝ)+1) := by
  choose a ha using fun j : ℕ => small (1/((j:ℝ)+1)) (by positivity)
  exact ⟨fun j => shapeDiagonalCutoff k (a j),fun j z => (shapeDiagonalCutoff_range k (a j) z).1,
    fun j z hz => (shapeDiagonalCutoff_eq_one (j:=a j) hz).ge,ha⟩

#print axioms diagonal_tests_from_cutoff_estimates
end KiwiLean.R404.Triangular
end
