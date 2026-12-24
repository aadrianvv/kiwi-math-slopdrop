import KiwiLean.R411.QuarterRatios
import KiwiLean.R411.SecondTestTheorem

/-! # The fractional test at z = 1/10 for small derivative orders

The factors `√n` in the reference jet and the Fourier estimate cancel.
The remaining lower bound is rational apart from a single square root of
the derivative order.
-/
namespace KiwiLean.R411.Quarter

open Real Spline
variable {n k : ℕ}

theorem fractionalF_scaled (hn : 100 ≤ n) : fractionalF n 0.1 * √(n:ℝ) ≤ 1.19 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hu : 10 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hl : 0.795 * √(n:ℝ) ≤ √(2*n/π - 1.5*0.1) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hn0.le, le_sub_iff_add_le, le_div_iff₀ pi_pos]
    nlinarith [pi_lt_d4]
  have hp := lt_of_lt_of_le (by positivity) hl
  have h1 : 2.78 / √(2*n/π - 1.5*0.1) * √(n:ℝ) ≤ 3.5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  have h2 : (2.3 / n) * √(n:ℝ) ≤ 0.23 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    nlinarith [Real.sq_sqrt hn0.le]
  rw [fractionalF, mul_assoc, add_mul, one_div, inv_mul_le_iff₀ pi_pos]
  linarith [pi_gt_d2]

private theorem fractionalG_scaled (hn : 100 ≤ n) :
    fractionalG n 0.1 ≤ 1.19 * 1.01^n := by
  have hg : fractionalG n 0.1 ≤ 3.17 := by
    refine le_trans (min_le_left _ _) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.1),
      Real.sqrt_nonneg (0.1:ℝ)]
  refine hg.trans (le_trans (b := 1.19 * (1.01:ℝ)^100) (by norm_num) ?_)
  gcongr
  norm_num

theorem power_bound (hn : 100 ≤ n) (hk : k ≤ n) :
    let a := (k:ℝ)/n
    fractionalF n 0.1 ^ (1-a) * fractionalG n 0.1 ^ a * √(n:ℝ) ≤
      1.19 * 1.01^k * (√(n:ℝ))^a := by
  let a := (k:ℝ)/n
  have hn' : 0 < n := by omega
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (by exact_mod_cast (show k ≤ n by omega))
  have hf := fractionalF_pos hn' 0.1
  have hg := fractionalG_pos (n := n) (by omega) (by norm_num : (0:ℝ) < 0.1)
  have he : ((1.01:ℝ)^n)^a = (1.01:ℝ)^k := by
    unfold a
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_natCast]
  change fractionalF n 0.1 ^ (1-a) * fractionalG n 0.1 ^ a * √(n:ℝ) ≤ _
  calc
    _ = (fractionalF n 0.1 * √(n:ℝ))^(1-a) * fractionalG n 0.1 ^ a * (√(n:ℝ))^a := by
      rw [Real.mul_rpow hf.le (by positivity), mul_right_comm _ ((√(n:ℝ))^(1-a)),
        mul_assoc _ ((√(n:ℝ))^(1-a)), ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    _ ≤ (1.19:ℝ)^(1-a) * (1.19*1.01^n)^a * (√(n:ℝ))^a := by
      have h := fractionalF_scaled hn
      have g := fractionalG_scaled hn
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), he, ← mul_assoc,
        ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

theorem small_power_bound (hn : 100 ≤ n) (hk : 4*k ≤ n) :
    let a := (k:ℝ)/n
    fractionalF n 0.1 ^ (1-a) * fractionalG n 0.1 ^ a * √(n:ℝ) ≤
      1.19 * 1.01^k * (√(n:ℝ))^a :=
  power_bound hn (by omega)

private theorem small_ratio_power (hn : 100 ≤ n) (hk : 4*k ≤ n) (hp : 0 < k) :
    (1+0.1*(coeff n (k-1)/coeff n k))^(3/2:ℝ) ≤ (1+0.00171*(k:ℝ))^2 := by
  let R := coeff n (k-1) / coeff n k
  have hr : 0 < R := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hh : R * n ≤ 1.71 * k := (small_ratio_bounds hn hk hp).2
  have hu : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  change (1+0.1*R)^(3/2:ℝ) ≤ _
  refine le_trans (b := (1+0.1*R)^2) ?_ ?_
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
  · apply pow_le_pow_left₀ (by positivity)
    nlinarith

def smallScale (k : ℕ) : ℚ := 0.97 * smallJet k / ((1+0.00171*k)^2 * 1.01^k)

theorem smallScale_pos (k : ℕ) : 0 < (smallScale k : ℝ) := by
  unfold smallScale
  push_cast
  have := smallJet_pos k
  positivity

theorem small_fractional_bound (hn : 100 ≤ n) (hk : 4*k ≤ n) (hp : 0 < k) :
    (smallScale k : ℝ) * √(k:ℝ) ≤ reference n k * secondFactor n k 0.1 := by
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  let a := (k:ℝ)/n
  let C := 1-4*√(0.1*(S-R)/(1+0.1*S))/π
  let A := (1+0.1*R)^(3/2:ℝ)
  let B := fractionalF n 0.1 ^ (1-a) * fractionalG n 0.1 ^ a
  let X := (√(n:ℝ))^a
  have hn' : 0 < n := by omega
  have hr : 0 < R := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hs : 1.23 * √(k:ℝ) ≤ √R * √(n:ℝ) := by
    rw [← Real.sqrt_mul hr.le]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hl : 1.52 * (k:ℝ) ≤ R * n := (small_ratio_bounds hn hk hp).1
    linarith
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by
    have := fractionalF_pos hn' 0.1
    have := fractionalG_pos (n := n) (by omega) (by norm_num : (0:ℝ) < 0.1)
    unfold B
    positivity
  have hx : 0 < X := by unfold X; positivity
  have h1 : A ≤ (1+0.00171*(k:ℝ))^2 := small_ratio_power hn hk hp
  have h2 : B * √(n:ℝ) ≤ 1.19 * 1.01^k * X := small_power_bound hn hk
  have h3 : 0.945 ≤ C := small_correction hn hk hp
  have h4 : (smallJet k:ℝ) * X ≤ reference n k := quarter_reference_lower hn hk
  have h5 := smallScale_pos k
  have h6 := smallJet_pos k
  have h7 := reference_pos (show k ≤ n by omega) hn'
  have h8 : 0 < C := by linarith
  change _ ≤ reference n k * (√R * C / (A * fractionalF n 0.1^(1-a) * fractionalG n 0.1^a))
  rw [mul_assoc A, ← mul_div_assoc, le_div_iff₀ (mul_pos ha hb),
    ← mul_le_mul_iff_left₀ (show 0 < √(n:ℝ) by positivity)]
  calc
    _ = (smallScale k : ℝ) * √(k:ℝ) * (A * (B * √(n:ℝ))) := by
      change _ * (A*B) * √(n:ℝ) = _
      ring
    _ ≤ (smallScale k : ℝ) * √(k:ℝ) * ((1+0.00171*(k:ℝ))^2 * (1.19*1.01^k*X)) := by
      gcongr
    _ = (smallJet k : ℝ) * X * (√(k:ℝ) * (0.97 * 1.19)) := by
      unfold smallScale
      push_cast
      field_simp
    _ ≤ (smallJet k : ℝ) * X * (√(k:ℝ) * (1.23 * 0.945)) := by
      gcongr _ * (_ * ?_)
      norm_num
    _ = (smallJet k : ℝ) * X * (1.23 * √(k:ℝ) * 0.945) := by ring
    _ ≤ reference n k * (√R * √(n:ℝ) * C) := by gcongr
    _ = _ := by ring

#print axioms small_fractional_bound

end KiwiLean.R411.Quarter
