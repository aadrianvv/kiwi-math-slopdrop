import KiwiLean.R411.FirstEndpoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # A direct lower bound for the reference jet at small derivative orders

Compare the successive trigonometric ratios to the Chebyshev recurrence.
The sine correction absorbs the cosine loss remaining after division by
`1-(j/n)^2`. Only a lower bound for the single factorial in σ is needed.
-/

namespace KiwiLean.R411
open Real Spline

variable {n j k : ℕ}

theorem small_angle_bound (hn : 256 ≤ n) (hj : j ≤ 49) :
    ang n j ≤ 0.301 := by
  have ha : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : (j:ℝ) ≤ 49 := by exact_mod_cast hj
  unfold ang
  refine le_trans (b := 49 * (3.1416/(2*256) : ℝ)) ?_ (by norm_num)
  gcongr
  exact pi_lt_d4.le

theorem quarter_angle_bound (hn : 100 ≤ n) (hj : 4*j ≤ n) :
    ang n j ≤ 0.393 := by
  have ha : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : 4*(j:ℝ) ≤ n := by exact_mod_cast hj
  have hn' : 0 < n := by omega
  unfold ang
  field_simp
  nlinarith [pi_lt_d4]

private theorem sine_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    Real.sin x ≤ x * (1-0.15*x^2) := by
  have h := le_of_abs_le (Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at h
  linarith only [h, pow_le_pow_of_le_one hx hu (show 3 ≤ 5 by decide), pow_nonneg hx 3]

private theorem ratio_correction {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.393) :
    Real.sin y * (1-0.4*x^2) ≤ y * Real.cos x := by
  have hy' := hx.trans hxy
  have hu : x^2 ≤ 0.16 := by nlinarith
  have h : (1-0.15*y^2) * (1-0.4*x^2) ≤ Real.cos x := by
    refine le_trans (b := (1-0.15*x^2) * (1-0.4*x^2)) ?_ ?_
    · apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    · refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  exact (mul_le_mul_of_nonneg_right (sine_upper hy' (by linarith)) (by linarith :
    0 ≤ 1-0.4*x^2)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hy')

theorem quarter_scaled_step (hn : 100 ≤ n) (hj : 4*(j+1) ≤ n) :
    0.468 * Real.sin (ang n (j+1)) * ((n:ℝ)^2 - (j:ℝ)^2) ≤
      Real.cos (ang n j) * ((j:ℝ)+1) * (2*n/2.719) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 ≤ ang n j := by unfold ang; positivity
  have hxy : ang n j ≤ ang n (j+1) := by unfold ang; gcongr; omega
  have hy := quarter_angle_bound hn hj
  have hc : 0 ≤ Real.cos (ang n j) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hs : 0 ≤ Real.sin (ang n (j+1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (hx.trans hxy) (by linarith [pi_gt_d2])
  have ht : (n:ℝ)^2 - (j:ℝ)^2 ≤ (1-0.4*(ang n j)^2)*n^2 := by
    have eq : ang n j * n = (j:ℝ) * π / 2 := by unfold ang; field_simp
    have ha : 0.4 * (ang n j * n)^2 ≤ (j:ℝ)^2 := by
      rw [eq, div_pow, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left
        (show π^2 ≤ 10 by nlinarith [pi_lt_d4,pi_pos]) (sq_nonneg (j:ℝ))]
    linarith only [ha]
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.468) hs)).trans ?_
  have h := mul_le_mul_of_nonneg_right (ratio_correction hx hxy hy) (sq_nonneg (n:ℝ))
  have eq : ang n (j+1) * Real.cos (ang n j) * (n:ℝ)^2 =
      Real.cos (ang n j) * ((j:ℝ)+1) * n * (π/2) := by
    unfold ang
    push_cast
    field_simp
  rw [eq] at h
  rw [show (2.719:ℝ) = 2719/1000 by norm_num]
  linarith only [h, mul_le_mul_of_nonneg_left pi_lt_d4.le
    (show 0 ≤ Real.cos (ang n j) * ((j:ℝ)+1) * n by positivity),
    (show 0 ≤ Real.cos (ang n j) * ((j:ℝ)+1) * n by positivity)]

theorem small_scaled_step (hn : 256 ≤ n) (hj : j < 49) :
    0.468 * Real.sin (ang n (j+1)) * ((n:ℝ)^2 - (j:ℝ)^2) ≤
      Real.cos (ang n j) * ((j:ℝ)+1) * (2*n/2.719) :=
  quarter_scaled_step (by omega) (by omega)

/-- A rational recurrence for a lower bound on the scaled coefficient. -/
def smallJet : ℕ → ℚ
  | 0 => 1
  | j+1 => smallJet j * (0.468 * (2*j+1) / (j+1))

theorem smallJet_pos (j : ℕ) : 0 < (smallJet j : ℝ) := by
  induction j with
  | zero => norm_num [smallJet]
  | succ j ih => rw [smallJet, Rat.cast_mul]; push_cast; positivity

theorem quarterJet_le (hn : 100 ≤ n) (hk : 4*k ≤ n) :
    (smallJet k : ℝ) * D n k ≤ coeff n k * (2*n/2.719)^k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  induction k with
  | zero => simp [smallJet, D, hn'.ne', Nat.factorial_ne_zero]
  | succ j ih =>
    have hj : j < n := by omega
    have hs : 0 < Real.sin (ang n (j+1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by unfold ang; positivity)
        (by linarith [quarter_angle_bound hn hk, pi_gt_d2])
    have hd : 0 < D n j := by unfold D; positivity
    have hstep := quarter_scaled_step hn hk
    rw [smallJet, Rat.cast_mul, pow_succ]
    push_cast
    apply (mul_le_mul_iff_left₀ (mul_pos hs (show (0:ℝ) < j+1 by positivity))).mp
    calc
      _ = (smallJet j : ℝ) * D n j *
          (0.468 * Real.sin (ang n (j+1)) * ((n:ℝ)^2 - j^2)) := by
        rw [show (n:ℝ)^2 - j^2 = (2*j+1) * D n (j+1) / D n j from
          (eq_div_iff hd.ne').mpr (D_step hj).symm]
        field_simp
      _ ≤ coeff n j * (2*n/2.719)^j *
          (Real.cos (ang n j) * ((j:ℝ)+1) * (2*n/2.719)) := by
        have hc := coeff_pos hj.le
        have hn'' : (j:ℝ) < n := by exact_mod_cast hj
        have hsq : 0 < (n:ℝ)^2 - j^2 := by nlinarith
        exact mul_le_mul (ih (by omega)) hstep (by positivity) (by positivity)
      _ = _ := by
        linear_combination - ((2*(n:ℝ)/2.719)^j * (2*n/2.719) * (j+1)) * coeff_step hj

theorem smallJet_le (hn : 256 ≤ n) (hk : k ≤ 49) :
    (smallJet k : ℝ) * D n k ≤ coeff n k * (2*n/2.719)^k :=
  quarterJet_le (by omega) (by omega)

theorem sigma_stirling_lower (hn : 0 < n) :
    √(n:ℝ) * (2*n/2.719)^n ≤ sigma n := by
  have he : Real.exp 1 ≤ 2.719 := by linarith [Real.exp_one_lt_d9]
  have hs : 2*√(n:ℝ) ≤ √(2*π*n) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α := ℝ) n)]
  unfold sigma
  calc
    _ = 2^(n-1) * (2*√(n:ℝ) * (n/2.719)^n) := by
      rw [mul_div_assoc, mul_pow]
      rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ, Nat.sub_add_cancel hn]]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Stirling.le_factorial_stirling n))
        (by positivity)
      gcongr

/-- Uniform replacement for (20) in the first quarter of orders. -/
theorem quarter_reference_lower (hn : 100 ≤ n) (hk : 4*k ≤ n) :
    (smallJet k : ℝ) * (√(n:ℝ))^((k:ℝ)/n) ≤ reference n k := by
  have hn' : 0 < n := by omega
  have hd : 0 < D n k := by unfold D; positivity
  have hb := coeff_pos (show k ≤ n by omega)
  have he : ((2*(n:ℝ)/2.719)^n)^((k:ℝ)/n) = (2*(n:ℝ)/2.719)^k := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_natCast]
  rw [reference, le_div_iff₀ hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (sigma_stirling_lower hn') (by positivity)) hb.le)
  rw [Real.mul_rpow (by positivity) (by positivity), he, mul_comm ((√(n:ℝ))^_),
    ← mul_assoc, mul_right_comm (smallJet k : ℝ)]
  exact mul_le_mul_of_nonneg_right (quarterJet_le hn hk) (by positivity)

theorem small_reference_lower (hn : 256 ≤ n) (hk : k ≤ 49) :
    (smallJet k : ℝ) * (√(n:ℝ))^((k:ℝ)/n) ≤ reference n k :=
  quarter_reference_lower (by omega) (by omega)

#print axioms quarter_reference_lower
#print axioms small_reference_lower

end KiwiLean.R411
