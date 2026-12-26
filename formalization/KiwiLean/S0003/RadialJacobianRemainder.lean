import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-! A uniform second-order remainder for the genuine scalar radial
Jacobian coefficient. This supplies the radial part of the metric
perturbation, not the tangential matrix estimate. -/
namespace KiwiLean.S0003
noncomputable section

private theorem three_pow_ge (n : ℕ) : n ≤ 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < 3^n := pow_pos (by decide) _
    omega

theorem binomial_second_error (k : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    |(1+t)^k-(1+(k:ℝ)*t)| ≤ (3:ℝ)^k*t^2 := by
  induction k with
  | zero => simpa using sq_nonneg t
  | succ k ih =>
    have hp : |1+t| ≤ 2 := by
      have hh := abs_add_le (1:ℝ) t
      rw [abs_one] at hh
      linarith
    have hpow : (k:ℝ) ≤ (3:ℝ)^k := by
      exact_mod_cast three_pow_ge k
    rw [show (1+t)^(k+1) - (1+((k+1:ℕ):ℝ)*t) =
      (1+t)*((1+t)^k-(1+(k:ℝ)*t))+(k:ℝ)*t^2 by
        rw [pow_succ];push_cast;ring]
    calc
      _ ≤ |(1+t)*((1+t)^k-(1+(k:ℝ)*t))|+|(k:ℝ)*t^2| := abs_add_le _ _
      _ ≤ 2*((3:ℝ)^k*t^2)+(k:ℝ)*t^2 := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*t^2)]
        exact add_le_add_left (mul_le_mul hp ih (abs_nonneg _) (by positivity)) _
      _ ≤ (3:ℝ)^(k+1)*t^2 := by
        rw [show (3:ℝ)^(k+1)=3^k*3 from pow_succ _ _]
        nlinarith only [mul_le_mul_of_nonneg_right hpow (sq_nonneg t)]

theorem quotient_radial_second_error (k : ℕ) (t s : ℝ)
    (ht : |t| ≤ 1) (hs : |s| ≤ 1/2) :
    |(1+t)^k/(1+s)-(1+(k:ℝ)*t-s)| ≤
      2*((3:ℝ)^k+(k:ℝ)+1)*(t^2+s^2) := by
  have hs' := abs_le.mp hs
  have hden : 0 < 1+s := by linarith
  have he := binomial_second_error k t ht
  have hid : (1+t)^k/(1+s)-(1+(k:ℝ)*t-s) =
      (((1+t)^k-(1+(k:ℝ)*t))+s^2-(k:ℝ)*t*s)/(1+s) := by
    field_simp [hden.ne'];ring
  rw [hid,abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  have hnum :
      |((1+t)^k-(1+(k:ℝ)*t))+s^2-(k:ℝ)*t*s| ≤
        (3:ℝ)^k*t^2+s^2+(k:ℝ)*(t^2+s^2) := by
    have hab : |t*s| ≤ t^2+s^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (t+s),sq_nonneg (t-s)]
    calc
      _ ≤ |((1+t)^k-(1+(k:ℝ)*t))+s^2| + |(k:ℝ)*t*s| := abs_sub _ _
      _ ≤ ((3:ℝ)^k*t^2+s^2)+(k:ℝ)*(t^2+s^2) := by
        have h1 := (abs_add_le ((1+t)^k-(1+(k:ℝ)*t)) (s^2)).trans
          (add_le_add he (by rw [abs_of_nonneg (sq_nonneg s)]))
        have h2 : |(k:ℝ)*t*s| ≤ (k:ℝ)*(t^2+s^2) := by
          rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
          exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)
        exact add_le_add h1 h2
  have hcoeff : (3:ℝ)^k*t^2+s^2+(k:ℝ)*(t^2+s^2) ≤
      ((3:ℝ)^k+(k:ℝ)+1)*(t^2+s^2) := by
    nlinarith only [mul_nonneg (show 0 ≤ (3:ℝ)^k by positivity) (sq_nonneg s),sq_nonneg t]
  have hhalf : 1/2 ≤ 1+s := by linarith
  have hpos : 0 ≤ ((3:ℝ)^k+(k:ℝ)+1)*(t^2+s^2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hpos)
  exact (hnum.trans hcoeff).trans (by nlinarith only [hmul])

#print axioms binomial_second_error
#print axioms quotient_radial_second_error
end
end KiwiLean.S0003
