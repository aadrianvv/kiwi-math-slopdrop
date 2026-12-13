import KiwiLean.P5d.FiniteCertificate
import KiwiLean.P5d.GridGain

/-! A logarithmic error bound for each sufficiently large dyadic
resolution, with explicit coefficient. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
noncomputable section

variable {d k m K : ℕ} {u : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}

private theorem logb_bounded {x : ℝ} (n : ℕ) (hx : 0 < x) (h : x ≤ 2^n) :
    logb 2 x ≤ n := by
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx h
  rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hh

private theorem combine_prices {γ z : ℝ} (hk : 2 ≤ k) (hK : 0 < K)
    (hl : (1/16:ℝ)*K ≤ z) (hu : z ≤ 33*(k:ℝ)^14*K)
    (ha : γ*k ≤ logb 2 ((1/16:ℝ)*K/2) + logb 2 116160 + 15*logb 2 k)
    (hb : logb 2 ((1/16:ℝ)*K/2) ≤ γ*k + logb 2 k + 3) :
    |logb 2 z / k - γ| ≤ 32*logb 2 k / k := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk' : 1 ≤ logb 2 k := by
    have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ k by exact_mod_cast hk)
    rwa [logb_self_eq_one (by norm_num)] at hh
  have h₁ : logb 2 116160 ≤ 17 := by
    simpa using logb_bounded 17 (by norm_num : (0:ℝ) < 116160) (by norm_num)
  have h₂ : logb 2 1056 ≤ 11 := by
    simpa using logb_bounded 11 (by norm_num : (0:ℝ) < 1056) (by norm_num)
  have hz : (1/16:ℝ)*K/2 ≤ z := (half_le_self (by positivity)).trans hl
  have hz' : z ≤ ((1/16:ℝ)*K/2)*1056*(k:ℝ)^14 := hu.trans_eq (by ring)
  have hlo := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (1/16:ℝ)*K/2) hz
  have hhi := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (lt_of_lt_of_le (by positivity : 0 < (1/16:ℝ)*K/2) hz) hz'
  rw [logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by norm_num),logb_pow] at hhi
  rw [show logb 2 z / k - γ = (logb 2 z - γ*k)/k by field_simp,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  push_cast at hhi
  exact abs_le.mpr ⟨by linarith only [hk',ha,h₁,hlo],by linarith only [hk',hb,h₂,hhi]⟩

def approximates (S : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (z : ℝ) : Prop :=
  |logb 2 z / k - gamma (wiener S)| ≤ 32*logb 2 k / k

theorem finite_estimates_of_witness (hkp : 2 ≤ k) (hm : m+1 = 2^k)
    (hK : 0 < K) (hu : 0 < u)
    (hv : 2 * traceVariance streamSteps (streamLaw S : Measure (GaussianStream d)) ≤
      ((m:ℝ)+1)*u^2)
    (hs : 1/16 + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < gapSurplus (wiener S) m K u)
    (ha : a (wiener S) k ≤ 33*(k:ℝ)^14*K) :
    approximates S k (a (wiener S) k) ∧
    approximates S k (finiteGaussian S strictLis (2^k)) ∧
    approximates S k (finiteGaussian S weakLis (2^k)) := by
  have hprice := (stream_iid S).certificate_price (wiener_spec S)
    (show 0 < k by omega) hm hK hu hv hs
  have hl := grid_gain_log (by omega) hK ha
  have he : 1/16 < gapSurplus (wiener S) m K u :=
    (le_add_of_nonneg_right (by positivity)).trans_lt hs
  have hlo := finiteGaussian_lower hu he
  obtain ⟨hmid,hhi⟩ := finiteGaussian_bounds S m
  rw [hm] at hlo hmid hhi
  have htop : finiteGaussian S weakLis (2^k) ≤ a (wiener S) k := hhi
  exact ⟨combine_prices hkp hK ((hlo.trans hmid).trans htop) ha hl hprice,
    combine_prices hkp hK hlo ((hmid.trans htop).trans ha) hl hprice,
    combine_prices hkp hK (hlo.trans hmid) (htop.trans ha) hl hprice⟩

theorem finite_estimates_of_gain (hg : GridGain (wiener S)
    (traceVariance streamSteps (streamLaw S : Measure (GaussianStream d)))) :
    ∀ᶠ k : ℕ in atTop,
      approximates S k (a (wiener S) k) ∧
      approximates S k (finiteGaussian S strictLis (2^k)) ∧
      approximates S k (finiteGaussian S weakLis (2^k)) := by
  filter_upwards [hg,eventually_ge_atTop 2] with k hk hkp
  obtain ⟨m,K,u,hm,hK,hu,hv,hs,ha⟩ := hk
  exact finite_estimates_of_witness hkp hm hK hu hv hs ha

#print axioms finite_estimates_of_gain
end
end KiwiLean.P5d
