module

public import KiwiLean.P16a.TiltedCover

/-! Reservoirs in the crossover range. The reference logarithm for a
composite label need not equal the logarithm of the ambient cutoff. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Finset Tilted

theorem cross_interval :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, log n/10 ≤ d → d ≤ log n/3 →
      log (log n)/2 ≤ d ∧ d ≤ log n := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,
    ht.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/5))]
    with n hn hh d hd hd'
  change 1 ≤ log n at hn
  change ‖log (log n)‖ ≤ 1/5*‖log n‖ at hh
  rw [norm_of_nonneg (log_nonneg hn),norm_of_nonneg (zero_le_one.trans hn)] at hh
  constructor <;> linarith

/-- All primes below the small-prime cutoff fit in a single reservoir. -/
theorem cross_prime_count :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, log n/10 ≤ d → d ≤ log n/3 →
      Nat.primeCounting ⌊exp (d+10000)⌋₊ ≤ reserve d := by
  filter_upwards [cross_interval,tilted_mean] with n hint hm d hd hd'
  obtain ⟨hl,hu⟩ := hint d hd hd'
  exact Nat.cast_le.mp ((hm d 3 hl hu le_rfl).2.trans (Nat.le_ceil _))

/-- Uniform partial covering at the crossover parameters. -/
theorem cross_cover :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (d V : ℝ) (r : ℕ),
      let L := log n
      let w := d+10000
      let M := reserve d
      L/10 ≤ d → d ≤ L/3 → L/2 ≤ V → V ≤ 2*L → 3 ≤ r → r ≤ 20 →
      ∀ (E : Finset ι) (T : ι → Finset ℕ) (q : ℝ),
        (∀ i ∈ E, T i ⊆ Nat.primesLE n) →
        (∀ i ∈ E, ∀ p ∈ T i, exp w < (p:ℝ)) →
        (∀ i ∈ E, (T i).card ≤ M) → 0 < q → q ≤ 1 →
        (∀ i ∈ E, q ≤ ∏ p ∈ T i, weight V d r p) →
        ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10/q ∧
          ∃ (c : ι → Fin k) (tail : Fin k → Finset ℕ), (∀ j, (tail j).card ≤ 5*M) ∧
            ∀ i ∈ F, T i ∪ Nat.primesLE ⌊exp w⌋₊ ⊆ tail (c i) := by
  filter_upwards [cross_interval,cover_at] with n hint hc ι d V r
  dsimp only
  intro hd hd' _ _ hr _
  obtain ⟨hl,hu⟩ := hint d hd hd'
  exact @hc ι d V r hl hu hr

end KiwiLean.P16a
