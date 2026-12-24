import KiwiLean.R199.SignStairs
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# R199: logarithmic recurrence for the absolute sign mean

Expanding log n as the sum of von Mangoldt over divisors and
applying the bounded jump estimates gives an approximate
mean-value inequality with a uniform additive error in log scale.
-/

namespace KiwiLean.R199.Sign

open Finset MeasureTheory Real
open ArithmeticFunction (vonMangoldt_sum vonMangoldt_nonneg)
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

variable (h : Sign)

private theorem entropy {X : ℝ} (hx : 1 ≤ X) :
    ∑ n ∈ segment ⌊X⌋₊, (log X - log n) ≤ X := by
  let k := ⌊X⌋₊
  have hk : 1 ≤ k := (Nat.one_le_floor_iff X).mpr hx
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kp' := zero_lt_one.trans_le kp
  have xp := zero_lt_one.trans_le hx
  have hpi := log_nonneg (show (1:ℝ) ≤ 2*π by linarith [Real.pi_gt_three])
  have hf := Stirling.le_log_factorial_stirling (n := k) (by omega)
  have he := log_le_sub_one_of_pos (div_pos xp kp')
  rw [log_div xp.ne' kp'.ne'] at he
  have hl := mul_le_mul_of_nonneg_right he kp'.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ kp'.ne'] at hl
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_segment,segment,
    show (1:ℕ) = 0+1 by rfl,Icc_add_one_left_eq_Ioc,sum_log_eq_log_factorial]
  change k * log X - log k.factorial ≤ X
  linarith [log_nonneg kp]

theorem log_identity {X : ℝ} (hx : 1 ≤ X) :
    |h.avg X * log X - ∑ m ∈ segment ⌊X⌋₊,
      Λ m / (m:ℝ) * h.value m * h.avg (X/m)| ≤ 1 := by
  have xp := zero_lt_one.trans_le hx
  have he : (∑ n ∈ segment ⌊X⌋₊, h.value n * log n) =
      X * ∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * h.value m * h.avg (X/m) := by
    have hh := divisor_pairs X (fun d n => h.value n * Λ d)
    simp_rw [← mul_sum,vonMangoldt_sum] at hh
    rw [hh,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have mp : 0 < m := (mem_Icc.mp hm).1
    have e : (∑ n ∈ segment ⌊X/m⌋₊, h.value (m*n)*Λ m) =
        h.value m * (∑ n ∈ segment ⌊X/m⌋₊, h.value n) * Λ m := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun n hn => by
        rw [h.mul _ _ mp.ne' (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)]
    rw [e,avg]
    field_simp
  have est (n : ℕ) (hn : n ∈ segment ⌊X⌋₊) :
      |h.value n*log X - h.value n*log n| ≤ log X - log n := by
    obtain ⟨lo,up⟩ := mem_Icc.mp hn
    have lp := log_le_log (show (0:ℝ) < n by exact_mod_cast (show 0 < n from lo))
      ((Nat.cast_le.mpr up).trans (Nat.floor_le xp.le))
    rw [← mul_sub,abs_mul,abs_value,one_mul,abs_of_nonneg (sub_nonneg.mpr lp)]
  have sum := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum est).trans (entropy hx))
  rw [sum_sub_distrib,← sum_mul,he] at sum
  apply le_of_mul_le_mul_left _ xp
  rw [mul_one,← abs_of_pos xp,← abs_mul,abs_of_pos xp,mul_sub,← mul_assoc,avg,
    mul_div_cancel₀ _ xp.ne']
  exact sum

theorem log_bound {X C : ℝ} (hx : 1 ≤ X) (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C) :
    |h.avg X| * log X ≤ (∫ t in 0..log X, |h.avg (exp t)|) + 32*exp (4*C) := by
  have hm := (mass_nonneg _).trans hc
  have hbig := Real.one_le_exp (show 0 ≤ 4*C by positivity)
  have hsum : |∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * h.value m * h.avg (X/m)| ≤
      ∑ m ∈ segment ⌊X⌋₊, Λ m / (m:ℝ) * |h.avg (X/m)| := by
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun m _ => ?_)
    rw [abs_mul,abs_mul,abs_value,mul_one,abs_of_nonneg
      (div_nonneg (vonMangoldt_nonneg (n := m)) (Nat.cast_nonneg _))]
  have e := (abs_sub_abs_le_abs_sub _ _).trans (h.log_identity hx)
  rw [abs_mul,abs_of_nonneg (log_nonneg hx)] at e
  linarith [h.avg_discrete hx,h.cost_le hc]

end
end KiwiLean.R199.Sign
