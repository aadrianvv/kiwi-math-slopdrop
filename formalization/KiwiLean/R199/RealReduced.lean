import KiwiLean.R199.HallLower
import KiwiLean.R199.GSLargeMean

/-!
# R199: the one-sided real-sign analytic inputs suffice

Attainment of the endpoint and sufficiency of prime alignment now
follow unconditionally from the Hall construction and from the
divisor-union discrepancy estimate, respectively. What is required
of the negative spectrum theorem is only its lower bound and the
necessity direction of its stability statement.
-/

namespace KiwiLean.R199

open Finset Filter

structure GSEndpoint : Prop where
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    -hallD-ε ≤ h.mean N
  necessity : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      |h.mean N + hallD| ≤ δ → mass (h.badPrimes (hallSign N) N) ≤ ε

/-- Prime alignment is sufficient to attain the lower extremal mean,
in the one-sided form which does not presuppose a spectrum bound. -/
theorem aligned_mean (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      mass (h.badPrimes (hallSign N) N) ≤ ε/4 → h.mean N + hallD ≤ ε := by
  filter_upwards [hall_lower (ε/4) (by positivity),eventually_gt_atTop 0] with N hL hn h ha
  have heq : (hallSign N).badPrimes h N = h.badPrimes (hallSign N) N := by
    ext p; simp [Sign.badPrimes,ne_comm]
  have miss := (hallSign N).neg_sdiff_bound h N
  rw [hallSign_negative,heq] at miss
  have sub : extremizer N ⊆ h.negative N ∪ (extremizer N \ h.negative N) := by
    intro n hn
    by_cases h : n ∈ h.negative N
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,h⟩)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  rw [add_mul,h.mean_mul_neg hn]
  unfold alpha at hL
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N)]

theorem GSEndpoint.corollary (hgs : GSEndpoint) : GSCorollary where
  lower := hgs.lower
  equality ε he := by
    obtain ⟨δ,hd,hδ⟩ := hgs.necessity ε he
    refine ⟨min δ (ε/4),by positivity,?_⟩
    filter_upwards [hδ,hgs.lower ε he,aligned_mean ε he] with N hN hL hA h
    exact ⟨fun h₁ => hN h (h₁.trans (min_le_left _ _)),
      fun h₂ => abs_le.mpr ⟨by linarith [hL h],hA h (h₂.trans (min_le_right _ _))⟩⟩

theorem realInput_of_endpoint (hgs : GSEndpoint) (happrox : GSMeanApproximation) :
    RealInput := realInput_of_GS hgs.corollary happrox

end KiwiLean.R199
