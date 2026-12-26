import KiwiLean.R404.RingRoughMeanLaws

/-! The ranked scalar profile from finite-domain charts and averaged
critical segment crossings. Both hypotheses concern only critical data. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff
open KiwiLean.R398.Arm.Transform.Stop.Peel GPSPlane.Cutoff.Moment

theorem nearCritical_profile_of_average_prices (charts : DomainCharts) (read : AveragePrices) :
    ∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
      (∀ c, CriticalCumulativeLimit c → c = cV) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      (∀ I : Set ℝ, IsCompact I → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        cardinalityParameter n p ∈ I →
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F 0 (cardinalityParameter n p)-1| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨e,ep,eh,input⟩ := nearCritical_profile_from_critical_arms
  obtain ⟨c,d,η,cp,dp,hp,order,disk,prices,gate,_⟩ := arm_inputs charts
  exact input ep le_rfl cp dp order hp disk prices (gate e ep eh)
    (all_laws_of_average_prices charts read)

#print axioms nearCritical_profile_of_average_prices
end KiwiLean.R404.Triangular
end
