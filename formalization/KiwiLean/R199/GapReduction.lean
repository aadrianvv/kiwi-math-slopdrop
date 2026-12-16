import KiwiLean.R199.LateSpectrum
import KiwiLean.R199.RealReduced
import KiwiLean.R199.EqualProducts

/-!
# Reduction to two coarse real-sign gaps

No spectrum, stability or profile-approximation theorem is an input
here. Once the mass of early negative primes is negligible, the
strict pair estimate supplies the sharp endpoint and its entire
prime-alignment conclusion. The example's exact limit is unconditional.
-/

namespace KiwiLean.R199

open Finset Filter Upper
open scoped symmDiff Topology
noncomputable section

theorem hall_limit : Tendsto (fun N => ((extremizer N).card : ℝ)/N) atTop (𝓝 alpha) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have ep : 0 < ε/2 := by positivity
  filter_upwards [hall_lower _ ep, late_upper ep, eventually_gt_atTop 1] with N low estimate hn
  have late : Late N ((hallSign N).negPrimes N) := by rw [hallSign_negPrimes]; exact hall_late hn
  have hi := estimate _ late
  rw [hallSign_negative] at hi
  have np : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_div_iff₀ np).mpr low,(div_le_iff₀ np).mpr hi]

theorem Sign.bad_triangle (a b c : Sign) (N : ℕ) :
    mass (a.badPrimes c N) ≤ mass (a.badPrimes b N) + mass (b.badPrimes c N) := by
  have sub : a.badPrimes c N ⊆ a.badPrimes b N ∪ b.badPrimes c N := by
    intro p hp
    obtain ⟨mem, ne⟩ := mem_filter.mp hp
    by_cases h : a.value p = b.value p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,by rwa [← h]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
  exact (mass_mono sub).trans (PhaseRatios.mass_union_le _ _)

theorem EarlyGap.upper (small : EarlyGap) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, ((h.negative N).card:ℝ) ≤ (alpha+ε)*N := by
  have ep : 0 < ε/2 := by positivity
  obtain ⟨δ, dp, gap⟩ := small _ ep
  filter_upwards [late_upper ep, gap] with N estimate bound h
  by_cases large : (alpha-δ)*N ≤ ((h.negative N).card:ℝ)
  · have early : mass (h.early N) ≤ ε/2 := bound _ large
    linarith [estimate _ (h.truncated_late N), h.truncate_size N,
      mul_le_mul_of_nonneg_left early (Nat.cast_nonneg N)]
  · exact (le_of_not_ge large).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

theorem EarlyGap.stability (small : EarlyGap) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      (alpha-δ)*N ≤ ((h.negative N).card:ℝ) → mass (h.badPrimes (hallSign N) N) ≤ ε := by
  let η := min (ε/2) 1
  have ep : 0 < η := by unfold η; positivity
  have es : η ≤ 1 := min_le_right _ _
  let σ := η^2/1600
  have sp : 0 < σ := by unfold σ; positivity
  obtain ⟨d, dp, gap⟩ := small _ sp
  refine ⟨min d σ, lt_min dp sp, ?_⟩
  filter_upwards [gap, late_stable ep es] with N bound estimate h large
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left d σ) (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right d σ) (Nat.cast_nonneg N)
  have early : mass (h.early N) ≤ σ := bound h (by linarith)
  have late : (alpha-η^2/800)*N ≤ (((h.truncated N).negative N).card:ℝ) := by
    have e := mul_le_mul_of_nonneg_left early (Nat.cast_nonneg N)
    have eq : η^2/800 = 2*σ := by unfold σ; ring
    rw [eq]
    linarith [h.truncate_size N]
  have first := (h.truncate_cost N).trans early
  have last := estimate _ (h.truncated_late N) late
  refine (Sign.bad_triangle h (h.truncated N) (hallSign N) N).trans ?_
  have sm : σ ≤ η := by unfold σ; nlinarith
  linarith [show η ≤ ε/2 from min_le_left _ _]

theorem EarlyGap.endpoint (small : EarlyGap) : GSEndpoint where
  lower ε pos := by
    filter_upwards [small.upper (show 0 < ε/2 by positivity),
      eventually_gt_atTop 0] with N bound hn h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by exact_mod_cast hn)
    rw [h.mean_mul_neg hn]
    have b := bound h
    unfold alpha at b
    linarith
  necessity ε pos := by
    obtain ⟨δ, dp, stable⟩ := small.stability pos
    refine ⟨2*δ, by positivity, ?_⟩
    filter_upwards [stable, eventually_gt_atTop 0] with N estimate hn h close
    apply estimate
    have bound := mul_le_mul_of_nonneg_right (abs_le.mp close).2 (Nat.cast_nonneg N)
    rw [add_mul, h.mean_mul_neg hn] at bound
    unfold alpha
    linarith

/-- Sharp equal-product theorem, conditional only on exclusion of
early negative mass and on the positive large-mean implication. -/
theorem erdos786_of_gaps (early : EarlyGap) (positive : LargeRealMean) :
    (∀ N : ℕ, (extremizer N).card ≤ M N ∧ M N ≤ M₂ N ∧ M₂ N ≤ N) ∧
    Tendsto (fun N => ((extremizer N).card : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M N : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M₂ N : ℝ)/N) atTop (𝓝 alpha) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A ⊆ segment N, EqualParity A → (alpha-δ)*N ≤ A.card →
        ((A ∆ extremizer N).card:ℝ) ≤ ε*N := by
  have input := early.endpoint.corollary.realInput positive
  have both (N : ℕ) := (finite_chain N).1.trans (finite_chain N).2.1
  refine ⟨finite_chain, hall_limit, input.limit M (fun N => ⟨(finite_chain N).1, (finite_chain N).2.1⟩),
    input.limit M₂ (fun N => ⟨both N, le_rfl⟩), ?_⟩
  intro ε ep
  obtain ⟨δ, dp, stable⟩ := input.stable_parity ep
  exact ⟨δ, dp, eventually_atTop.mp stable⟩

end
end KiwiLean.R199
