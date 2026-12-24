import KiwiLean.R007.DominanceBudget

/-! # Polynomial upper bounds for graphical partitions and dominance

The number of disjoint four-cut tests can grow proportionally to log n.
The same positive exponent applies to all four exact probabilities.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Real SideCLT

theorem logarithmic_budget (t : Tuning) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (t.J:ℝ)*4^m ≤ temperature n ∧
      ((2*4^m+1+(4^m+1)*4^m:ℕ):ℝ) ≤ 2*temperature n ∧
      (n:ℝ)^(t.rate/32) * exp (-t.rate*m) ≤ exp t.rate := by
  let A := ((t.J:ℝ)+5)^2 * continuumArea b
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A^2))] with n hn hu
  let m := ⌊log n/32⌋₊
  have hp : (0:ℝ) < n := by positivity
  have hh : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have hm : (m:ℝ) ≤ log n/32 := Nat.floor_le (by positivity)
  have h1 : ((4:ℝ)^m)^4 ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.log_le_log_iff (by positivity) hp,Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    have hl : log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith only [hm,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)]
  have he : ((t.J:ℝ)+5)*((4:ℝ)^m)^2 ≤ temperature n := by
    have hc := continuum_area_at_center_pos
    apply le_of_sq_le_sq _ (temperature_pos n).le
    apply le_of_mul_le_mul_right _ hc
    rw [temperature_size n hn]
    have h2 := mul_le_mul (Real.le_sqrt_of_sq_le hu) h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hp.le] at h2
    unfold A at h2
    convert h2 using 1
    ring
  have hx : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
  have hy : (4:ℝ)^m ≤ ((4:ℝ)^m)^2 := by nlinarith
  refine ⟨m,?_,?_,?_⟩
  · apply le_trans _ he
    exact mul_le_mul (by linarith) hy (by positivity) (by positivity)
  · push_cast
    have hh' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.J) (sq_nonneg ((4:ℝ)^m))
    nlinarith [temperature_pos n]
  · have hf : log n/32 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    rw [Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hf.le t.rate_pos.le]

end KiwiLean.R007.Switch.Pressure

namespace KiwiLean.R007
open Filter Real SideCLT Switch Switch.Pressure

theorem dominance_polynomial_upper :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^c * (conjugateProbability n).toReal ≤ A ∧
      (n:ℝ)^c * (graphicalProbability n).toReal ≤ A ∧
      (n:ℝ)^c * (orderedProbability n).toReal ≤ A ∧
      (n:ℝ)^c * (comparableProbability n).toReal ≤ A := by
  obtain ⟨t⟩ := tuning_exists
  obtain ⟨C,hc,h⟩ := partition_price
  let B := 2*C+C*exp 2
  let D := C^2+C+2*C*exp 2
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < D := by unfold D; positivity
  refine ⟨t.rate/32,(B+2*D)*exp t.rate,div_pos t.rate_pos (by norm_num),by positivity,?_⟩
  filter_upwards [h,logarithmic_budget t] with n hn hm
  obtain ⟨m,h1,h2,h3⟩ := hm
  have aux (x : ℝ) (hx : x ≤ (B+2*D)*exp (-t.rate*m)) :
      (n:ℝ)^(t.rate/32)*x ≤ (B+2*D)*exp t.rate := by
    apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hv := conjugate_bound hc hn t m h1 h2
  have hw := ordered_bound hc hn t m h1 h2
  have hv' : (conjugateProbability n).toReal ≤ (B+2*D)*exp (-t.rate*m) :=
    hv.trans (mul_le_mul_of_nonneg_right (show B ≤ B+2*D by linarith) (exp_pos _).le)
  have hw' : 2 * (orderedProbability n).toReal ≤ (B+2*D)*exp (-t.rate*m) := by
    apply (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) (exp_pos _).le
  exact ⟨aux _ hv',aux _ ((graphical_le_conjugate _).trans hv'),
    aux _ ((show (orderedProbability n).toReal ≤ 2 * (orderedProbability n).toReal by
      linarith [show 0 ≤ (orderedProbability n).toReal from ENNReal.toReal_nonneg]).trans hw'),
    aux _ ((comparable_le_twice _).trans hw')⟩

#print axioms dominance_polynomial_upper
end KiwiLean.R007
