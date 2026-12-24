import KiwiLean.P4a.LampertiSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Reconstruction on the mixed-sign side from two positive filtered families.
The variable n stands for j − 2 in the manuscript. -/
namespace KiwiLean.P4a
open Real
noncomputable section

def share (H a w : ℝ) (n : ℕ) := (a*w/balance H) * tail H n

def amplitude (H a w : ℝ) (n : ℕ) :=
  √(share H a w n * ((rate H n)^2 - a^2))

/-- Covariance at lag t ≥ 0 of the unit OU filter with rates 0 < a < l. -/
def filterCov (a l t : ℝ) := ((l/a)*exp (-a*t) - exp (-l*t))/(l^2-a^2)

def part (H a w t : ℝ) (n : ℕ) :=
  (amplitude H a w n)^2 * filterCov a (rate H n) t

variable {H a w t : ℝ}

theorem gap_pos (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (n : ℕ) :
    0 < (rate H n)^2 - a^2 := by
  have h := ha'.trans_lt (rate_gt_one h₁ n)
  nlinarith

theorem share_pos (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (hw : 0 < w) (n : ℕ) :
    0 < share H a w n :=
  mul_pos (div_pos (mul_pos ha hw) (balance_pos (by linarith) h₁)) (tail_pos h₀ h₁ n)

theorem amplitude_pos (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (n : ℕ) : 0 < amplitude H a w n :=
  Real.sqrt_pos.2 (mul_pos (share_pos h₀ h₁ ha hw n) (gap_pos h₁ ha ha' n))

theorem amplitude_sq (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (n : ℕ) :
    (amplitude H a w n)^2 = share H a w n * ((rate H n)^2 - a^2) :=
  Real.sq_sqrt (mul_pos (share_pos h₀ h₁ ha hw n) (gap_pos h₁ ha ha' n)).le

theorem part_expand (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (t : ℝ) (n : ℕ) :
    part H a w t n = (w / balance H * exp (-a*t)) * (rate H n * tail H n)
       - (a*w / balance H) * (tail H n * exp (-(rate H n)*t)) := by
  have hD := balance_pos (show 0 < H by linarith) h₁
  rw [part,amplitude_sq h₀ h₁ ha ha' hw,filterCov,mul_assoc,
    mul_div_cancel₀ _ (gap_pos h₁ ha ha' n).ne',share]
  field_simp

theorem part_sum (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 ≤ t) :
    HasSum (part H a w t)
      (w * exp (-a*t) - (a*w/balance H)*(slow H t - corr H t)) := by
  have hp : 0 < H := by linarith
  have hD := balance_pos hp h₁
  convert ((weighted_tail_sum h₀ h₁).mul_left (w / balance H * exp (-a*t))).sub
    ((fast_sum hp h₁ ht).mul_left (a*w/balance H)) using 1
  · funext n
    exact part_expand h₀ h₁ ha ha' hw t n
  · field_simp

theorem filtered_series (h₀ : 1/2 < H) (h₁ : H < 1) (ht : 0 ≤ t) :
    HasSum (fun n ↦ part H H (1/2) t n + part H (1-H) H t n) (corr H t) := by
  have hp : 0 < H := by linarith
  have hD := balance_pos hp h₁
  have h := (part_sum h₀ h₁ hp h₁.le (show (0:ℝ) < 1/2 by norm_num) ht).add
    (part_sum h₀ h₁ (sub_pos.mpr h₁) (by linarith) hp ht)
  convert h using 1
  have hsum : (H*(1/2)/balance H) + (1-H)*H/balance H = 1 := by
    rw [← add_div,div_eq_one_iff_eq hD.ne',balance]
    ring
  unfold slow
  linear_combination (exp (-H*t)/2 + H * exp (-(1-H)*t) - corr H t) * hsum

#print axioms amplitude_pos
#print axioms part_sum
#print axioms filtered_series
end
end KiwiLean.P4a
