import KiwiLean.P5d.HighSimple
import KiwiLean.P5d.SimpleModel
import KiwiLean.P5d.AttainedExponent

/-! The simple walk uses ordinary, unscaled signed coordinate steps.
Its common exponent is also the attained maximal dimension for
standard Brownian motion. The dimension is held fixed in every
walk or path assertion, then sent to infinity in the rate estimates. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology
noncomputable section

theorem signed_axis_dimension :
    Tendsto (fun d : ℕ ↦ (d:ℝ)*exponent (identityMatrix d)) atTop (𝓝 1) ∧
    ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ (d:ℝ)*C d) atTop (𝓝 1) ∧
      ∀ d : ℕ, 2 ≤ d → 0 < C d ∧
        (∃ Q : ProbabilityMeasure (ℕ → Simple.Direction d),
          iIndepFun (fun n (y : ℕ → Simple.Direction d) ↦ y n)
            (Q : Measure (ℕ → Simple.Direction d)) ∧
          ∀ n : ℕ, HasLaw (fun y : ℕ → Simple.Direction d ↦ y n) (Simple.directions d)
            (Q : Measure (ℕ → Simple.Direction d))) ∧
        (∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
          {Y : Ω → ℕ → Simple.Direction d}, Measurable Y →
          iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω) →
          (∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions d) (P : Measure Ω)) →
          Tendsto (fun n : ℕ ↦ log (expectedStrict P (Simple.steps Y) n) / log n)
            atTop (𝓝 (exponent (identityMatrix d))) ∧
          Tendsto (fun n : ℕ ↦ log (expectedWeak P (Simple.steps Y) n) / log n)
            atTop (𝓝 (exponent (identityMatrix d))) ∧
          (∀ᵐ ω ∂(P : Measure Ω),
            Tendsto (fun n : ℕ ↦ log (strictLis n (Simple.steps Y ω)) / log n)
              atTop (𝓝 (exponent (identityMatrix d))) ∧
            Tendsto (fun n : ℕ ↦ log (weakLis n (Simple.steps Y ω)) / log n)
              atTop (𝓝 (exponent (identityMatrix d)))) ∧
          (∀ᶠ n : ℕ in atTop, expectedWeak P (Simple.steps Y) n < (n:ℝ)^(C d)) ∧
          ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n : ℕ in atTop,
            (weakLis n (Simple.steps Y ω):ℝ) < (n:ℝ)^(C d)) ∧
        ∀ᵐ f : WalkPath d ∂(wiener (identityMatrix d) : Measure (WalkPath d)),
          ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
            (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) T) ∧
            dimH T = ENNReal.ofReal (exponent (identityMatrix d)) ∧
            IsGreatest {v | ∃ E : Set (↥unitInterval),
              (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) E) ∧ dimH E = v} (dimH T) ∧
            IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v} (dimH T) := by
  obtain ⟨C,hC,hC',hu⟩ := simple_upper_exponents
  refine ⟨identity_limit,C,hC,hC',?_⟩
  intro d hd
  obtain ⟨hc,hh⟩ := hu d hd
  refine ⟨hc,Simple.signed_axis_model (by omega),?_,?_⟩
  · intro Ω _ P Y hm hi hl
    obtain ⟨hs,hw,ha⟩ := Simple.simple_exponent hd hm hi hl
    exact ⟨hs,hw,ha,hh hm hi hl⟩
  · have hs : (identityMatrix d).PosDef := Matrix.PosDef.one
    exact ((stream_iid (identityMatrix d)).attained_exponent hd hs
      (stream_covariance hs.posSemidef)).2.2.2

#print axioms signed_axis_dimension
end
end KiwiLean.P5d.High
