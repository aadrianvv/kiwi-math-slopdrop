import KiwiLean.P5d.DimensionMaxima
import KiwiLean.P5d.HighDimension
import KiwiLean.P5d.SimpleLogLog

/-! Full fixed-covariance theorem, coordinate order. The covariance
alone selects both the Brownian comparison law and its exponent.
The hypothesis on exponential moments occurs only in the final
logarithmic refinement. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped ENNReal Topology
noncomputable section

theorem full_fixed_covariance_theorem :
    Tendsto (fun d : ℕ ↦ (d:ℝ) * exponent (1 : Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 1) ∧
    ∀ {d : ℕ}, 2 ≤ d → ∀ {S : Matrix (Fin d) (Fin d) ℝ}, S.PosDef →
      Tendsto (fun k : ℕ ↦ logb 2 (a (wiener S) k) / k) atTop (𝓝 (exponent S)) ∧
      (∀ᶠ k : ℕ in atTop,
        |logb 2 (a (wiener S) k) / k - exponent S| ≤ 32*logb 2 k / k ∧
        |logb 2 (finiteGaussian S strictLis (2^k)) / k - exponent S| ≤ 32*logb 2 k / k ∧
        |logb 2 (finiteGaussian S weakLis (2^k)) / k - exponent S| ≤ 32*logb 2 k / k) ∧
      (∀ᵐ f : WalkPath d ∂(wiener S : Measure (WalkPath d)),
        ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
          (∀ i : Fin d, StrictMonoOn (fun t ↦ f t i) T) ∧ MonotoneOn f T ∧
          dimH T = ENNReal.ofReal (exponent S) ∧
          upperMinkowski T = ENNReal.ofReal (exponent S) ∧
          IsGreatest {v | ∃ E : Set (↥unitInterval),
            (∀ i : Fin d, StrictMonoOn (fun t ↦ f t i) E) ∧ dimH E = v}
            (ENNReal.ofReal (exponent S)) ∧
          IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v}
            (ENNReal.ofReal (exponent S)) ∧
          IsGreatest {v | ∃ E : Set (↥unitInterval),
            (∀ i : Fin d, StrictMonoOn (fun t ↦ f t i) E) ∧ upperMinkowski E = v}
            (ENNReal.ofReal (exponent S)) ∧
          IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ upperMinkowski E = v}
            (ENNReal.ofReal (exponent S))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d},
        WalkIID X (P : Measure Ω) → stepCovariance X (P : Measure Ω) = S →
        Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop (𝓝 (exponent S)) ∧
        Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop (𝓝 (exponent S)) ∧
        (∀ᵐ ω ∂(P : Measure Ω),
          Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop (𝓝 (exponent S)) ∧
          Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop (𝓝 (exponent S))) ∧
        (LightTails X (P : Measure Ω) →
          LogLogBound (expectedStrict P X) (exponent S) (692 + exponent S * log 2) ∧
          LogLogBound (expectedWeak P X) (exponent S) (692 + exponent S * log 2) ∧
          ∀ᵐ ω ∂(P : Measure Ω),
            LogLogBound (fun n ↦ (strictLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2) ∧
            LogLogBound (fun n ↦ (weakLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2)) := by
  refine ⟨High.identity_limit,?_⟩
  intro d hd S hs
  refine ⟨(wiener_spec S).exponent,finite_gaussian_approximation hd hs,dimension_maxima hd hs,?_⟩
  intro Ω _ P X h he
  obtain ⟨hl,hu,ha⟩ := h.common_exponent hd hs he
  exact ⟨hl,hu,ha,h.exponential_loglog hd hs he⟩

#print axioms full_fixed_covariance_theorem
#print axioms Simple.simple_loglog
#print axioms High.signed_axis_dimension
end
end KiwiLean.P5d