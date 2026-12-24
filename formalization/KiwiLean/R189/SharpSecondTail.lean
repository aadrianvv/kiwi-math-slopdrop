import KiwiLean.R189.SharpPeelScales

/-!
# R189 small peels: uniform absorption of the second outside range

SMALL-PEELS.md §1.3, lines 183–190. After paying B/s the exponent is
0.49 β H−2−β; at a sufficiently large rank it is at least 0.24 β H.
The logarithmic cap handles arbitrarily small σ, not merely the
largest admissible width. We use a concrete conservative rank witness.
-/

noncomputable section

open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.SharpPeelScales

namespace KiwiLean.R189.SharpSecondTail

/-- Uniformly in σ, the normalized second-range bound is at most
400 H 2^(-H), once the literal eventual scalar conditions hold. -/
theorem second_range_uniform_decay {β σ H : ℝ} (βPositive : 0 < β) (σPositive : 0 < σ)
    (hLarge : 8192 ≤ H) (σFixed : σ ≤ 1 / 8192)
    (σLog : σ ≤ Real.log (H + 2) ^ (-1 / β))
    (rankBudget : 2 + β ≤ (1 / 4 : ℝ) * β * H)
    (logLarge : (2 : ℝ) ^ (25 : ℕ) ≤ Real.log (H + 2)) :
    400 * peelRadius H * ((32 : ℝ) ^ H * σ ^ ((49 / 100 : ℝ) * β * H - 2 - β)) ≤
      400 * H * (2 : ℝ) ^ (-H) := by
  let v := Real.log (H + 2)
  let a := (6 / 25 : ℝ) * β * H
  have hPositive : 0 < H := by linarith
  have σLeOne : σ ≤ 1 := σFixed.trans (by norm_num)
  have aNonnegative : 0 ≤ a := by positivity
  have vPositive : 0 < v := (by positivity : 0 < (2 : ℝ) ^ (25 : ℕ)).trans_le logLarge
  have tail :
      σ ^ ((49 / 100 : ℝ) * β * H - 2 - β) ≤ (2 : ℝ) ^ (-6 * H) := by
    calc
      _ ≤ σ ^ a := Real.rpow_le_rpow_of_exponent_ge σPositive σLeOne
        (by dsimp only [a]; linarith only [rankBudget])
      _ ≤ (v ^ (-1 / β)) ^ a := Real.rpow_le_rpow σPositive.le σLog aNonnegative
      _ = v ^ (-(6 / 25 : ℝ) * H) := by
        rw [← Real.rpow_mul vPositive.le]
        congr 1
        dsimp only [a]
        field_simp [βPositive.ne']
      _ ≤ ((2 : ℝ) ^ (25 : ℕ)) ^ (-(6 / 25 : ℝ) * H) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) logLarge (by nlinarith only [hPositive])
      _ = _ := by
        rw [← Real.rpow_natCast (2 : ℝ) 25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have cancellation : (32 : ℝ) ^ H * (2 : ℝ) ^ (-6 * H) = (2 : ℝ) ^ (-H) := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    _ ≤ 400 * H * ((32 : ℝ) ^ H * (2 : ℝ) ^ (-6 * H)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (peelRadius_le_rank hLarge) (by norm_num))
        (mul_le_mul_of_nonneg_left tail (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [cancellation]

/-- A concrete bound for the remaining fixed exponential. -/
theorem second_range_fixed_decay_budget {H : ℝ} (hLarge : 8192 ≤ H) :
    400 * H * (2 : ℝ) ^ (-H) ≤ (1 / 1000 : ℝ) / H := by
  have hPositive : 0 < H := by linarith
  have decay : (2 : ℝ) ^ (-H) ≤ Real.exp (-(H / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by
      have scaled := mul_le_mul_of_nonneg_right log_two_bounds.1 hPositive.le
      nlinarith only [scaled])
  have big : (400 * 720 * (2 : ℝ) ^ 6) ≤ (1 / 1000 : ℝ) * H ^ 4 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (8192 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hLarge _) (by norm_num)
  calc
    _ ≤ 400 * H * (720 / (H / 2) ^ 6) :=
      mul_le_mul_of_nonneg_left (decay.trans (exp_neg_le_six (by positivity))) (by positivity)
    _ = (400 * 720 * (2 : ℝ) ^ 6) / H ^ 5 := by field_simp [hPositive.ne']
    _ ≤ ((1 / 1000 : ℝ) * H ^ 4) / H ^ 5 :=
      div_le_div_of_nonneg_right big (by positivity)
    _ = _ := by field_simp [hPositive.ne']

/-- Exact eventual rank witness, uniform over the whole sharp σ cap.
The witness is deliberately large; the source needs no optimal h₀. -/
theorem exists_second_range_tail_rank {β : ℝ} (βPositive : 0 < β) :
    ∃ h₀ : ℕ, 8192 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h → ∀ σ : ℝ, 0 < σ → σ ≤ sharpCap β h →
      400 * peelRadius (h : ℝ) * ((32 : ℝ) ^ (h : ℝ) *
        σ ^ ((49 / 100 : ℝ) * β * (h : ℝ) - 2 - β)) ≤ (1 / 1000 : ℝ) / (h : ℝ) := by
  let r : ℝ := max 8192 (max (4 * (2 + β) / β) (Real.exp ((2 : ℝ) ^ (25 : ℕ))))
  let h₀ := Nat.ceil r
  have rLe : r ≤ (h₀ : ℝ) := Nat.le_ceil r
  have h₀Large : 8192 ≤ h₀ := by
    have : (8192 : ℝ) ≤ (h₀ : ℝ) := (le_max_left _ _).trans rLe
    exact_mod_cast this
  refine ⟨h₀, h₀Large, ?_⟩
  intro h hAbove σ σPositive σCap
  have realAbove : r ≤ (h : ℝ) := rLe.trans (by exact_mod_cast hAbove)
  have hLarge : (8192 : ℝ) ≤ (h : ℝ) := (le_max_left _ _).trans realAbove
  have scaled : 4 * (2 + β) / β ≤ (h : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans realAbove
  have rankBudget : 2 + β ≤ (1 / 4 : ℝ) * β * (h : ℝ) := by
    have := (div_le_iff₀ βPositive).mp scaled
    nlinarith only [this]
  have expBudget : Real.exp ((2 : ℝ) ^ (25 : ℕ)) ≤ (h : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans realAbove
  have logLarge : (2 : ℝ) ^ (25 : ℕ) ≤ Real.log ((h : ℝ) + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (expBudget.trans (by linarith))
  have σFixed : σ ≤ 1 / 8192 := (σCap.trans (min_le_left _ _)).trans_eq (by norm_num)
  have σLog : σ ≤ Real.log ((h : ℝ) + 2) ^ (-1 / β) := σCap.trans (min_le_right _ _)
  exact (second_range_uniform_decay βPositive σPositive hLarge σFixed σLog rankBudget logLarge).trans
    (second_range_fixed_decay_budget hLarge)

end KiwiLean.R189.SharpSecondTail
