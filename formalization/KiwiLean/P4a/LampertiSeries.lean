import KiwiLean.P4a.LampertiWeights

/-! Exact log-time covariance at every nonnegative lag, including zero.
The sign change at the Brownian index forces the filtered construction
only on the smooth side. -/
namespace KiwiLean.P4a
open Finset Real
noncomputable section

def fbmCov (H u v : ℝ) := (u^(2*H) + v^(2*H) - |u-v|^(2*H)) / 2

def corr (H t : ℝ) := (exp (-H*t) + exp (H*t) * (1-(1-exp (-t))^(2*H))) / 2

def slow (H t : ℝ) := exp (-H*t)/2 + H * exp (-(1-H)*t)

theorem lamperti_covariance (H s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-H*s) * exp (-H*(s+t)) * fbmCov H (exp (s+t)) (exp s) = corr H t := by
  have hu : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hd : |exp (s+t) - exp s| = exp (s+t) * (1 - exp (-t)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))),
      mul_one_sub,← exp_add,add_neg_cancel_right]
  have ha : exp (-H*s) * exp (-H*(s+t)) * (exp (s+t))^(2*H) = exp (H*t) := by
    rw [← exp_mul,← exp_add,← exp_add]
    congr 1
    ring
  have hb : exp (-H*s) * exp (-H*(s+t)) * (exp s)^(2*H) = exp (-H*t) := by
    rw [← exp_mul,← exp_add,← exp_add]
    congr 1
    ring
  unfold fbmCov corr
  rw [hd,Real.mul_rpow (exp_pos _).le hu,← ha,← hb]
  ring

variable {H t : ℝ}

@[simp] theorem corr_zero (h : 0 < H) : corr H 0 = 1 := by
  simp [corr,Real.zero_rpow (show 2*H ≠ 0 by positivity)]

theorem corr_half (t : ℝ) : corr (1/2) t = exp (-(1/2)*t) := by
  unfold corr
  rw [show (2:ℝ)*(1/2)=1 by norm_num,rpow_one,sub_sub_cancel,
    ← exp_add,show 1/2*t + -t = -(1/2)*t by ring]
  ring

theorem fast_exp (H t : ℝ) (n : ℕ) :
    exp (-(rate H n)*t) = exp (H*t) * exp (-t)^(n+2) := by
  rw [← exp_nat_mul,← exp_add]
  unfold rate
  congr 1
  push_cast
  ring

theorem fast_sum (h₀ : 0 < H) (h₁ : H < 1) (ht : 0 ≤ t) :
    HasSum (fun n ↦ tail H n * exp (-(rate H n)*t)) (slow H t - corr H t) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (signed_power
    (p := 2*H) (by positivity) (by linarith)
    (exp_pos (-t)).le (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
  rw [sum_range_succ _ 1,sum_range_one] at hh
  simp only [signed_zero,signed_one,pow_zero,pow_one,mul_one] at hh
  convert hh.mul_left (exp (H*t)/2) using 1
  · funext n
    rw [fast_exp,tail]
    ring
  · unfold slow corr
    rw [show exp (-(1-H)*t) = exp (H*t) * exp (-t) by
      rw [← exp_add]; congr 1; ring]
    ring

def ordinaryWeight (H : ℝ) : ℕ → ℝ
  | 0 => 1/2
  | 1 => H
  | n+2 => -tail H n

def ordinaryRate (H : ℝ) : ℕ → ℝ
  | 0 => H
  | 1 => 1-H
  | n+2 => rate H n

theorem rough_weights (h₀ : 0 < H) (h₁ : H < 1/2) (n : ℕ) :
    0 < ordinaryWeight H n ∧ 0 < ordinaryRate H n := by
  match n with
  | 0 => exact ⟨by norm_num [ordinaryWeight],h₀⟩
  | 1 => exact ⟨h₀,by unfold ordinaryRate; linarith⟩
  | n+2 => exact ⟨neg_pos.mpr (tail_neg h₀ h₁ n),
      zero_lt_one.trans (rate_gt_one (by linarith) n)⟩

theorem ordinary_series (h₀ : 0 < H) (h₁ : H < 1/2) (ht : 0 ≤ t) :
    HasSum (fun n ↦ ordinaryWeight H n * exp (-(ordinaryRate H n)*t)) (corr H t) := by
  apply (hasSum_nat_add_iff' 2).mp
  rw [sum_range_succ _ 1,sum_range_one]
  convert (fast_sum h₀ (by linarith) ht).neg using 1
  · funext n
    rw [ordinaryRate,ordinaryWeight,neg_mul]
  · rw [ordinaryWeight,ordinaryWeight,ordinaryRate,ordinaryRate,slow]
    ring

theorem ordinary_total (h₀ : 0 < H) (h₁ : H < 1/2) : HasSum (ordinaryWeight H) 1 := by
  simpa [corr_zero h₀] using ordinary_series h₀ h₁ (le_refl 0)

#print axioms lamperti_covariance
#print axioms fast_sum
#print axioms ordinary_series
#print axioms ordinary_total
end
end KiwiLean.P4a
