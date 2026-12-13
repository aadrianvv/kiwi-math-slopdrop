import KiwiLean.P5d.HighWindowMoment
import KiwiLean.P5d.HighIterationBase
import KiwiLean.P5d.WalkRecurrence
import KiwiLean.P5d.WordMean

/-! Convexity turns the p-th moment recursion into a mean exponent
bound, without any higher moment assumption on individual steps. -/
namespace KiwiLean.P5d.High
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {d p A B D : ℕ} {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → VectorD d}

theorem mean_pow_le (h : Measurable X) (hp : 0 < p) (n : ℕ) :
    (wordMean weakLis X μ n)^p ≤ moment X μ p n := by
  have hc : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x^p) := convexOn_pow p
  exact hc.map_integral_le (f := fun ω ↦ (weakLis n (X ω) : ℝ))
    ((continuous_id.pow p).continuousOn) isClosed_Ici
    (Eventually.of_forall fun ω ↦ show (0:ℝ) ≤ (weakLis n (X ω) : ℝ) from
      Nat.cast_nonneg (α := ℝ) (weakLis n (X ω)))
    ((weak_wordScore d).integrable h n) (moment_integrable h hp n)

theorem moment_rate (h : Measurable X) (hp : 0 < p)
    (hD : 1 < D) (hB : B = A*D) (hA : 0 < A)
    (hl : Tendsto (fun n : ℕ ↦ log (wordMean weakLis X μ n) / log n) atTop (𝓝 γ))
    (hr : ∀ M : ℕ, 0 < M → moment X μ p (B*M) ≤ 3*(B:ℝ)*moment X μ p (A*M)) :
    γ ≤ logb 2 (3*(B:ℝ)) / ((p:ℝ)*logb 2 D) :=
  rate_of_recursion hp hD hB hA
    (fun _ hn ↦ (weak_wordScore d).mean_pos h (weak_pos hn))
    (mean_pow_le h hp) hl hr

#print axioms mean_pow_le
#print axioms moment_rate
end
end KiwiLean.P5d.High
