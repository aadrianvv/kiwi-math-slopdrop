import KiwiLean.R199.ShortPairs
import KiwiLean.R199.HallPrecision
import KiwiLean.R199.HallObjective

/-!
# Scales and explicit logarithmic bounds for the crossing argument

The short interval ends at 2a, the comparison endpoint is b=1+a, and
a uniform separation in the large-tau case already holds at c=1.38.
-/

namespace KiwiLean.R199.Crossing

open Finset Real Upper Hall
noncomputable section

def c : ℝ := 1.38

theorem a_tight : 0.6065 < a ∧ a < 0.6066 := by
  have inv : a^2 * exp 1 = 1 := by
    rw [a,sq,← exp_add, ← exp_add,show -(1:ℝ)/2 + -(1:ℝ)/2 + 1 = 0 by norm_num,exp_zero]
  have low := mul_le_mul_of_nonneg_left exp_one_gt_d9.le (sq_nonneg a)
  have high := mul_le_mul_of_nonneg_left exp_one_lt_d9.le (sq_nonneg a)
  constructor <;> nlinarith [a_pos]

theorem b_pos : 0 < b := by unfold b; linarith [a_pos]
theorem one_two_a : 1 < 2*a := by linarith [a_half]
theorem two_a_c : 2*a < c := by unfold c; linarith [a_tight.2]
theorem c_b : c < b := by unfold c b; linarith [a_half]
theorem b_three_a : b < 3*a := by unfold b; linarith [a_half]
theorem three_a_two : 3*a < 2 := by linarith [a_tight.2]
theorem two_a_b : 2*a < b := two_a_c.trans c_b
theorem b_two : b < 2 := b_three_a.trans three_a_two

theorem log_a : log a = -1/2 := log_exp _

theorem log_two_a : log (2*a) = log 2 - 1/2 := by
  rw [log_mul (by norm_num) a_pos.ne',log_a];ring

theorem log_b : log b < 0.475 := by
  apply (log_lt_iff_lt_exp b_pos).mpr
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.475) 6)
  norm_num [sum_range_succ,Nat.factorial,b]
  linarith [a_tight.2]

theorem log_c : log c < 0.3221 := by
  apply (log_lt_iff_lt_exp (by unfold c; norm_num)).mpr
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3221) 6)
  norm_num [sum_range_succ,Nat.factorial,c]

theorem log_short {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 2*a) :
    (9/5)*(t-1) ≤ 2*log t := by
  let w := (t-1)/(2*a-1)
  have pos := sub_pos.mpr one_two_a
  have nn : 0 ≤ w := div_nonneg (sub_nonneg.mpr lo) pos.le
  have rest : 0 ≤ 1-w := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith))
  have chord := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr
    (zero_lt_one.trans one_two_a)) (Set.mem_Ioi.mpr zero_lt_one) nn rest (by ring)
  have eq : w*(2*a-1) = t-1 := div_mul_cancel₀ _ pos.ne'
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,log_two_a,
    show w*(2*a)+(1-w)*1 = t by linarith] at chord
  linarith [mul_le_mul_of_nonneg_left (show 9/5*(2*a-1) ≤ 2*(log 2-1/2) by
    linarith [log_two_gt_d9,a_tight.2]) nn]

theorem log_middle {t : ℝ} (lo : 2*a ≤ t) (hi : t ≤ c) :
    0.386 + (7/5)*(t-2*a) ≤ 2*log t := by
  have tp := (zero_lt_one.trans one_two_a).trans_le lo
  have ap := zero_lt_one.trans one_two_a
  have h := log_le_sub_one_of_pos (div_pos ap tp)
  rw [log_div ap.ne' tp.ne',log_two_a] at h
  have k := (le_div_iff₀ tp).mp (show log 2-1/2-log t+1 ≤ 2*a/t by linarith)
  apply le_of_mul_le_mul_right _ tp
  unfold c at hi
  linarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le tp.le,
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

theorem inv_a : a⁻¹ = B := by
  apply log_injOn_pos (Set.mem_Ioi.mpr (inv_pos.mpr a_pos))
    (Set.mem_Ioi.mpr (zero_lt_one.trans_le one_B))
  rw [log_inv,log_a,log_B];ring

theorem hall_eq : hallD = 2*log b - 4*H B := by
  have eq : 1+B = b/a := by rw [← inv_a,b]; field_simp [a_pos.ne'];ring
  change 2*log (1+B)-1-4*H B = _
  rw [eq, log_div b_pos.ne' a_pos.ne', log_a];ring

end
end KiwiLean.R199.Crossing
