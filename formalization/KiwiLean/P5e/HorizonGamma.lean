import KiwiLean.P5e.HorizonMean
import KiwiLean.P5e.HorizonRate

/-! Final transfer from identically distributed stopping-block durations
and clipped triadic rewards to the planar Brownian exponent. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Finset
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ProbabilityMeasure (WalkPath 2)}
  {Ξ : Type} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ} {X : Ξ → ℕ → VectorD 2}
  {F : Ω → ℕ → ℕ} {T τ : ℕ → Ω → ℝ} {Y : Ω → ℝ≥0 → VectorD 2}
  {C ε : ℝ}

theorem anchored_gamma (hi : WalkIID X (P : Measure Ξ))
    (hB : BrownianMesh X (P : Measure Ξ) B) (hε : 0 < ε)
    (hlaw : ∀ i, IdentDistrib (τ 0) (τ i) μ μ)
    (ht : ∀ i, Measurable (τ i))
    (hs : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < τ 0 ω} ≤ C / x^(1/3:ℝ))
    (hd : ∀ k, ∀ᵐ ω ∂μ, T k ω = ∑ i ∈ range k, τ i ω)
    (hf : ∀ k, Measurable (fun ω ↦ F ω k))
    (ha : ∀ k, ∀ᵐ ω ∂μ, RewardWitness (Y ω) (T k ω) (F ω k))
    (hw : ∀ N : ℕ, 0 < N → ∃ W : Ω → WalkPath 2,
      HasLaw W (B : Measure (WalkPath 2)) μ ∧ ∀ᵐ ω ∂μ, Rescaled (Y ω) N (W ω))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ ω, min (F ω k:ℝ) H ∂μ) / H) :
    (1+ε)/3 ≤ gamma B := by
  obtain ⟨A,hA,he⟩ := early_reward hlaw ht hs hd hf hc
  refine gamma_of_horizons hB hA hε ?_
  filter_upwards [rough_bound hi hB] with N hr
  intro hdy j hN
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨W,hW,hres⟩ := hw N hn
  exact finite_mean hn hN (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (he j) (ha _) hW hres (hr hdy)

#print axioms anchored_gamma
end
end KiwiLean.P5e.Bonus
