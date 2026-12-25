module

public import KiwiLean.Wave44_5

@[expose] public section

open scoped BigOperators Topology Polynomial NNReal
open Filter Set Polynomial

namespace KiwiLean.Wave44_5

theorem wave44_5_ranked_closure :
    (∀ q : ℕ, 2 ≤ q → Transcendental ℚ ((1 - ∑' i, borderMass q i : ℝ):ℂ)) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ a : ℂ, IsAlgebraic ℚ a → a ≠ 0 → ‖a‖ < 1 →
      ¬ dyadicPole q a → Transcendental ℚ (fullExtension q a)) ∧
    (∀ q : ℕ, 2 ≤ q → MeromorphicOn (fullExtension q) {a | ‖a‖ < 1}) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ a : ℂ, ‖a‖ < 1 →
      (SimplePole (fullExtension q) a ↔ dyadicPole q a) ∧
      (¬ dyadicPole q a → AnalyticAt ℂ (fullExtension q) a)) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ a : ℂ, ‖a‖ = 1 →
      ¬ ∃ (g : ℂ → ℂ) (r : ℝ), 0 < r ∧
        MeromorphicOn g (Metric.ball a r) ∧
        Set.EqOn g (fullExtension q) (Metric.ball a r ∩ {z | ‖z‖ < 1})) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ d : ℕ, ∀ p : ℕ → ℂ[X], p d ≠ 0 →
      ¬ (∀ᶠ z in 𝓝 (0:ℂ),
        ∑ i ∈ Finset.range (d+1), (p i).eval z * iteratedDeriv i (wordSeries q) z = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact unbordered_limiting_probability_transcendental_direct q hq
  · intro q hq a ha ha0 ha1 hp
    exact every_regular_point_transcendental_direct q hq a ha ha0 ha1 hp
  · intro q hq
    exact fullExtension_meromorphic q hq
  · intro q hq a ha
    exact fullExtension_exact_poles q hq a ha
  · intro q hq a ha
    exact natural_boundary q hq a ha
  · intro q hq d p hd
    exact wordSeries_not_dfinite q hq d p hd

#print axioms unbordered_limiting_probability_transcendental_direct
#print axioms every_regular_point_transcendental_direct
#print axioms fullExtension_meromorphic
#print axioms fullExtension_exact_poles
#print axioms natural_boundary
#print axioms wordSeries_not_dfinite
#print axioms wave44_5_ranked_closure

end KiwiLean.Wave44_5
