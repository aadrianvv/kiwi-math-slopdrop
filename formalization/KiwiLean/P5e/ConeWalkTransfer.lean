import KiwiLean.P5e.ConeWord

/-! Conditional identification from mean rates, not a sharpness
assumption disguised as a cone theorem. Only upper bounds for the weak
score and lower bounds for the strict score on dyadic *means* enter.
The full-horizon almost sure comparisons are consequences. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter Real KiwiLean.P5d
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d : ℕ} {K : Set (VectorD d)} {X : Ω → ℕ → VectorD d} {γ : ℝ}

theorem sample_ge_one (K : Set (VectorD d)) (x : ℕ → VectorD d)
    (n : ℕ) (hn : 0 < n) : 1 ≤ (lis K n x:ℝ) := by
  exact_mod_cast (show 1 ≤ lis K n x from lis_pos K hn x)

theorem sample_mono (K : Set (VectorD d)) (x : ℕ → VectorD d) :
    Monotone (fun n ↦ (lis K n x:ℝ)) :=
  fun _ _ h ↦ Nat.cast_le.mpr (chain_mono (R := Step K) (x := walk x) h)

theorem walk_lower (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hl : RateLower (fun m ↦ meanLis K P X (2^m)) γ) (c : ℝ) (hc : c < γ) :
    (∀ᶠ n in atTop, c < log (meanLis K P X n) / log n) ∧
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n in atTop, c < log (lis K n (X ω)) / log n := by
  refine ⟨all_horizons_lower (mean_ge_one h hk) (mean_mono h hk) hl c hc,?_⟩
  filter_upwards [ae_lower h hk hl] with ω hω
  exact all_horizons_lower (sample_ge_one K (X ω)) (sample_mono K (X ω)) hω c hc

theorem walk_upper (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hγ : 0 ≤ γ) (hu : RateUpper (fun m ↦ meanLis K P X (2^m)) γ)
    (c : ℝ) (hc : γ < c) :
    (∀ᶠ n in atTop, log (meanLis K P X n) / log n < c) ∧
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n in atTop, log (lis K n (X ω)) / log n < c := by
  refine ⟨all_horizons_upper hγ (mean_ge_one h hk) (mean_mono h hk) hu c hc,?_⟩
  filter_upwards [ae_upper h hk hu] with ω hω
  exact all_horizons_upper hγ (sample_ge_one K (X ω)) (sample_mono K (X ω)) hω c hc

theorem one_limit (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K)
    (hγ : 0 ≤ γ) (hl : RateLower (fun m ↦ meanLis K P X (2^m)) γ)
    (hu : RateUpper (fun m ↦ meanLis K P X (2^m)) γ) :
    Tendsto (fun n : ℕ ↦ log (meanLis K P X n) / log n) atTop (𝓝 γ) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (lis K n (X ω)) / log n) atTop (𝓝 γ) := by
  refine ⟨all_horizons_limit hγ (mean_ge_one h hk) (mean_mono h hk) hu hl,?_⟩
  filter_upwards [ae_lower h hk hl,ae_upper h hk hu] with ω hl' hu'
  exact all_horizons_limit hγ (sample_ge_one K (X ω)) (sample_mono K (X ω)) hu' hl'

theorem walk_limits (h : WalkIID X (P : Measure Ω)) (hk : IsClosed K)
    (hγ : 0 ≤ γ) (hl : RateLower (fun m ↦ meanLis (interior K) P X (2^m)) γ)
    (hu : RateUpper (fun m ↦ meanLis K P X (2^m)) γ) :
    Tendsto (fun n : ℕ ↦ log (meanLis (interior K) P X n) / log n) atTop (𝓝 γ) ∧
    Tendsto (fun n : ℕ ↦ log (meanLis K P X n) / log n) atTop (𝓝 γ) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (lis (interior K) n (X ω)) / log n) atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ ↦ log (lis K n (X ω)) / log n) atTop (𝓝 γ) := by
  have hi : MeasurableSet (interior K) := isOpen_interior.measurableSet
  have hp (m : ℕ) : 1 ≤ meanLis (interior K) P X (2^m) := mean_ge_one h hi _ (by positivity)
  have he (m : ℕ) : meanLis (interior K) P X (2^m) ≤ meanLis K P X (2^m) :=
    mean_le h hi hk.measurableSet interior_subset _
  obtain ⟨a,ha⟩ := one_limit h hi hγ hl (hu.mono hp he)
  obtain ⟨b,hb⟩ := one_limit h hk.measurableSet hγ (hl.mono hp he) hu
  exact ⟨a,b,ha.and hb⟩

#print axioms walk_lower
#print axioms walk_upper
#print axioms walk_limits
end
end KiwiLean.P5e.KOrder