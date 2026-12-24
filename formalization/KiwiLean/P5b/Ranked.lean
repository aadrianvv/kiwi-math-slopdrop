import KiwiLean.P5b.Examples
import KiwiLean.P5b.Prediction

/-! The three named continuous walks at every positive distribution
parameter, at the same strict-subsequence horizon. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ}

/-- The checked sharp comparison and the literal prediction's failure. -/
def Ranked (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  Comparison X μ ∧
  Tendsto (fun n : ℕ ↦ strictMean X μ n / prediction n) atTop (nhds 0) ∧
  (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (strictLis n (sample X ω):ℝ) / prediction n)
    atTop (nhds 0)) ∧
  TendstoInMeasure μ (fun n ω ↦ (strictLis n (sample X ω):ℝ) / prediction n)
    atTop (fun _ ↦ 0)

theorem Comparison.ranked (hc : Comparison X μ) (h : IID X μ) : Ranked X μ :=
  ⟨hc, hc.refutation h⟩

theorem ranked_gaussian (h : IID X μ) {v : ℝ≥0} (hv : 0 < v)
    (hl : μ.map (X 0) = gaussianReal 0 v) : Ranked X μ :=
  (gaussian h hv hl).ranked h

theorem ranked_uniform (h : IID X μ) {a : ℝ} (ha : 0 < a)
    (hl : pdf.IsUniform (X 0) (Icc (-a) a) μ volume) : Ranked X μ :=
  (uniform h ha hl).ranked h

theorem ranked_laplace (h : IID X μ) {b : ℝ} (hb : 0 < b)
    (hl : μ.map (X 0) = laplaceLaw b) : Ranked X μ :=
  (laplace h hb hl).ranked h

#print axioms ranked_gaussian
#print axioms ranked_uniform
#print axioms ranked_laplace
end
end KiwiLean.P5b
