import KiwiLean.P5d.HighIdentity
import KiwiLean.P5d.CanonicalExponent

/-! Explicit all-dimensional lower bound. The sole asymptotic
input is the already identified fixed-covariance exponent. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Matrix Filter Real
open scoped Topology
noncomputable section

theorem lower_rate {J : ℕ} (hJ : 1 < J) {s : ℕ → ℝ} {β : ℝ}
    (hs : Tendsto (fun n : ℕ ↦ log (s n) / log n) atTop (𝓝 β))
    (h : ∀ j : ℕ, (2:ℝ)^j/2 ≤ s (J^j)) :
    log 2 / log J ≤ β := by
  have hp : (1:ℝ) < J := by exact_mod_cast hJ
  have hl := Real.log_pos hp
  have ht := hs.comp (tendsto_pow_atTop_atTop_of_one_lt hJ)
  have he : Tendsto (fun j : ℕ ↦ log 2 / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun j : ℕ ↦ log 2 - log 2 / (j:ℝ)) atTop (𝓝 (log 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := log 2)).sub he
  refine (div_le_iff₀ hl).mpr (le_of_tendsto_of_tendsto he'
    (ht.mul_const (log J)) ?_)
  filter_upwards [eventually_gt_atTop 0] with j hj
  change log 2 - log 2 / (j:ℝ) ≤ log (s (J^j)) / log ((J^j:ℕ):ℝ) * log J
  have hb := Real.log_le_log (by positivity) (h j)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hb
  rw [Nat.cast_pow,Real.log_pow,show log (s (J^j)) / ((j:ℝ)*log J) * log J =
    log (s (J^j)) / (j:ℝ) by field_simp]
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hh := div_le_div_of_nonneg_right hb hj'.le
  rwa [sub_div,mul_comm (j:ℝ),mul_div_cancel_right₀ _ hj'.ne'] at hh

theorem radix_gt (d : ℕ) : 1 < radix d := by
  have hp : 1 < attempts d := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
  exact hp.trans_le (Nat.le_mul_of_pos_right _ (show 0 < 1+gapFactor d+1 by omega))

theorem radix_log {d : ℕ} (hd : 1 ≤ d) :
    logb 2 (radix d) ≤ d+20+4*logb 2 d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ (d:ℝ)^4 := one_le_pow₀ hd'
  have hj : (radix d:ℝ) ≤ (2:ℝ)^(d+20)*d^4 := by
    unfold radix ratio attempts gapFactor
    push_cast
    rw [pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^d by positivity),
      show 0 ≤ (2:ℝ)^d by positivity]
  have ht : (0:ℝ) < radix d := by exact_mod_cast zero_lt_one.trans (radix_gt d)
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) ht hj
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
    logb_self_eq_one (by norm_num),mul_one] at hh
  push_cast at hh
  exact hh

theorem identity_lower {d : ℕ} (hd : 2 ≤ d) :
    1 / (d+20+4*logb 2 d) ≤ exponent (identityMatrix d) := by
  have hs : (identityMatrix d).PosDef := PosDef.one
  have hl := ((stream_iid (identityMatrix d)).common_exponent hd hs
    (stream_covariance hs.posSemidef)).1
  have hr := lower_rate (radix_gt d) hl (reference_binary_mean (by omega))
  have hp : (1:ℝ) < radix d := by exact_mod_cast radix_gt d
  refine (one_div_le_one_div_of_le (logb_pos (by norm_num : (1:ℝ) < 2) hp)
    (radix_log (by omega : 1 ≤ d))).trans ?_
  rw [logb,one_div,inv_div]
  exact hr

#print axioms identity_lower
end
end KiwiLean.P5d.High
