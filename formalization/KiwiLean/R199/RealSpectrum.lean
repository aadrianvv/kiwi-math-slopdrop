import KiwiLean.R199.RealInput
import KiwiLean.R199.SignDiscrepancy

/-!
# R199 §§5,6,9: using the real spectrum and its equality statement

The external result is stated as a hypothesis: the sign specialization
of Granville–Soundararajan, *The spectrum of multiplicative functions*,
Corollary 1. Its equality characterization is written in uniform ε–δ
form, measuring prime discrepancy from the Hall–Montgomery sign. The
possible endpoint prime is assigned the positive label consistently.
The real large-positive-mean input from §4 is kept separate.
-/

namespace KiwiLean.R199

open Finset Filter

/-- Uniform real spectrum lower bound, with both directions of the
asymptotic equality characterization. -/
structure GSCorollary : Prop where
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    -hallD-ε ≤ h.mean N
  equality : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      (|h.mean N + hallD| ≤ δ → mass (h.badPrimes (hallSign N) N) ≤ ε) ∧
      (mass (h.badPrimes (hallSign N) N) ≤ δ → |h.mean N + hallD| ≤ ε)

/-- The positive-mean estimate needed for downward induction. -/
def LargeRealMean : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
    hallD+ε ≤ h.mean N → mass (h.negPrimes N) < 1/3

namespace GSCorollary

theorem upper_negative (hgs : GSCorollary) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      ((h.negative N).card : ℝ) ≤ (alpha+ε)*N := by
  filter_upwards [hgs.lower (2*ε) (by positivity),eventually_gt_atTop 0] with N hN hn h
  have hh := mul_le_mul_of_nonneg_right (hN h) (Nat.cast_nonneg N)
  rw [h.mean_mul_neg hn] at hh
  unfold alpha
  linarith

theorem lower_example (hgs : GSCorollary) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (alpha-ε)*N ≤ ((extremizer N).card : ℝ) := by
  obtain ⟨δ,hd,hδ⟩ := hgs.equality (2*ε) (by positivity)
  filter_upwards [hδ,eventually_gt_atTop 0] with N hN hn
  have hzero : mass ((hallSign N).badPrimes (hallSign N) N) = 0 := by
    simp [Sign.badPrimes,mass]
  have hh := (abs_le.mp ((hN (hallSign N)).2 (hzero.le.trans hd.le))).2
  have hb := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N)
  rw [add_mul,(hallSign N).mean_mul_neg hn,hallSign_negative] at hb
  unfold alpha
  linarith

theorem stability_negative (hgs : GSCorollary) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      (alpha-δ)*N ≤ ((h.negative N).card : ℝ) →
        (((h.negative N) \ extremizer N).card : ℝ) ≤ ε*N := by
  obtain ⟨δ,hd,hδ⟩ := hgs.equality ε he
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [hδ,hgs.lower δ hd,eventually_gt_atTop 0] with N hN hlow hn h hh
  have hnear : |h.mean N + hallD| ≤ δ := by
    apply abs_le.mpr
    refine ⟨by linarith [hlow h],?_⟩
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    rw [add_mul,h.mean_mul_neg hn]
    unfold alpha at hh
    linarith
  have hprime := (hN h).1 hnear
  rw [← hallSign_negative N]
  exact (h.neg_sdiff_bound (hallSign N) N).trans
    ((mul_le_mul_of_nonneg_left hprime (Nat.cast_nonneg N)).trans_eq (mul_comm _ _))

theorem realInput (hgs : GSCorollary) (hlarge : LargeRealMean) : RealInput where
  upper := hgs.upper_negative
  lower := hgs.lower_example
  stability := hgs.stability_negative
  large_mean δ hd := by
    filter_upwards [hlarge (2*δ) (by positivity),eventually_gt_atTop 0] with N hN hn h hh
    apply hN h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    rw [h.mean_mul_pos hn]
    unfold alpha at hh
    linarith

end GSCorollary

end KiwiLean.R199
