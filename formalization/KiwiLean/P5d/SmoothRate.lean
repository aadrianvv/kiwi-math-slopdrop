import KiwiLean.P5d.GaussianGap
import KiwiLean.P5d.SmoothGrid
import KiwiLean.P5d.CanonicalApproximation
import KiwiLean.P5d.LogLogTransfer

/-! From two finite Gaussian gap estimates to a uniform logarithmic
rate for both orders, in mean and almost surely. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d k : ℕ} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

def GapPrices (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    finiteGaussian S (gapScore (168*(k:ℝ)^24)) (2^k) ≤ 16*expectedStrict P X (2^k) ∧
    expectedWeak P X (2^k) ≤ 16*finiteGaussian S (gapScore (-(72*(k:ℝ)^24))) (2^k)

theorem smoothed_means
    (hd : 2 ≤ d) (hs : S.PosDef) (hc : GapPrices P X S) :
    ∀ᶠ k : ℕ in atTop,
      a (wiener S) k ≤ 144*(k:ℝ)^313*expectedStrict P X (2^k) ∧
      expectedWeak P X (2^k) ≤ 144*(k:ℝ)^313*a (wiener S) k := by
  have hf := (stream_iid S).full_of_posDef hs (stream_covariance hs.posSemidef)
  filter_upwards [hc,(stream_iid S).smooth_grid (wiener_spec S) hf hd]
    with k hprice hg
  obtain ⟨m,hm,hlo,hhi⟩ := hg
  obtain ⟨hl,hu⟩ := hprice
  rw [← hm,finiteGaussian_gap,show (Real.sqrt (m+1:ℕ))⁻¹*(168*(k:ℝ)^24) =
    14*smoothSlack m k by unfold smoothSlack Gain.noise; push_cast; ring,hm] at hl
  rw [← hm,finiteGaussian_gap,show (Real.sqrt (m+1:ℕ))⁻¹*(-(72*(k:ℝ)^24)) =
    -(6*smoothSlack m k) by unfold smoothSlack Gain.noise; push_cast; ring,hm] at hu
  constructor
  · exact hlo.trans ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 9*(k:ℝ)^313)).trans_eq
      (by ring))
  · exact hu.trans ((mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))

private theorem poly_price {x y : ℝ} (hk : 144 ≤ k)
    (hx : 0 < x) (hy : 0 < y) (h : x ≤ 144*(k:ℝ)^313*y) :
    log x ≤ 314*log k + log y := by
  have hk' : (144:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hl := log_le_log hx (h.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by positivity)) hy.le))
  rw [log_mul (by positivity) hy.ne',log_mul hp.ne' (by positivity),log_pow] at hl
  push_cast at hl
  linarith only [hl]

theorem WalkIID.dyadic_smooth_log (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (hc : GapPrices P X S) :
    DyadicLogBound (expectedStrict P X) (exponent S) 346 ∧
    DyadicLogBound (expectedWeak P X) (exponent S) 346 := by
  have hcell : DyadicLogBound (fun n ↦ cellMean n (wiener S)) (exponent S) 32 :=
    dyadicLogBound_of_logb ((finite_gaussian_approximation hd hs).mono fun _ hm ↦ hm.1)
  unfold DyadicLogBound
  rw [← eventually_and]
  filter_upwards [hcell,smoothed_means hd hs hc,eventually_ge_atTop 144] with k hk hc' hp
  have hsw : expectedStrict P X (2^k) ≤ expectedWeak P X (2^k) :=
    integral_mono (h.strict_integrable _) (h.weak_integrable _)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak _ _))
  have h₁ := zero_lt_one.trans_le (h.strict_mean_pos _ (by positivity : 0 < (2:ℕ)^k))
  have h₂ := zero_lt_one.trans_le (a_ge_one (wiener S) k)
  have hlo := poly_price hp h₂ h₁ hc'.1
  have hhi := poly_price hp (h₁.trans_le hsw) h₂ hc'.2
  have hmid := log_le_log h₁ hsw
  change |log (a (wiener S) k) - exponent S * (k * log 2)| ≤ 32 * log (k:ℝ) at hk
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hlo,hhi,hmid,hl,hu]

def SmoothedRate (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  LogLogBound (expectedStrict P X) (exponent S) (692 + exponent S * log 2) ∧
  LogLogBound (expectedWeak P X) (exponent S) (692 + exponent S * log 2) ∧
  ∀ᵐ ω ∂(P : Measure Ω),
    LogLogBound (fun n ↦ (strictLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2) ∧
    LogLogBound (fun n ↦ (weakLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2)

theorem WalkIID.loglog_of_gap_prices (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (hc : GapPrices P X S) :
    SmoothedRate P X S := by
  obtain ⟨hl,hu⟩ := h.dyadic_smooth_log hd hs hc
  unfold SmoothedRate
  rw [show (692:ℝ) = 2*346 by norm_num,show (696:ℝ) = 2*(346+2) by norm_num]
  exact h.loglog_transfer_bound (gamma_nonneg (wiener S))
    (by norm_num : (0:ℝ) ≤ 346) (by norm_num : (0:ℝ) ≤ 346) hl hu

#print axioms smoothed_means
#print axioms WalkIID.dyadic_smooth_log
#print axioms WalkIID.loglog_of_gap_prices
end
end KiwiLean.P5d