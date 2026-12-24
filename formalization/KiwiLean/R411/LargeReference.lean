import KiwiLean.R411.LargeSigma
import KiwiLean.R411.KernelEnergy

/-! # The reference estimate for small complementary orders

In the reversed recurrence for the Chebyshev jets an elementary square
identity absorbs the factor `1-(j/n)^2` from the forward estimate.
-/
namespace KiwiLean.R411
open Real Spline
variable {n k j : ℕ}

private theorem reverse_square {h : ℕ} (he : h+j+1 = n) :
    (n:ℝ)^2 * (j+1) * (2*h+1) ≤ ((n:ℝ)^2 - j^2) * ((n:ℝ)^2 - h^2) := by
  rw [← he]
  push_cast
  have hh : 0 ≤ (j:ℝ) * (j+1) * ((h+1)^2+j) := by positivity
  linarith only [hh]

private theorem reverse_step (hn : 256 ≤ n) (hj : j < 49) {h : ℕ} (he : h+j+1 = n) :
    0.854 * (0.745 * (n:ℝ)) * Real.sin (ang n (j+1)) * (2*h+1) ≤
      Real.cos (ang n j) * ((n:ℝ)^2 - h^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj' : (j:ℝ) < n := by exact_mod_cast (show j < n by omega)
  have hh : 0 < (n:ℝ)^2 - j^2 := by nlinarith
  have hc : 0 ≤ Real.cos (ang n j) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    nlinarith [small_angle_bound hn hj.le, show 0 ≤ ang n j by unfold ang; positivity]
  have hs : 0 ≤ Real.sin (ang n (j+1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold ang; positivity)
      (by linarith [small_angle_bound hn (show j+1 ≤ 49 by omega), pi_gt_d2])
  have hd : 0.854*(0.745*(n:ℝ))*Real.sin (ang n (j+1))*((n:ℝ)^2-j^2) ≤
      Real.cos (ang n j) * (n:ℝ)^2 * (j+1) := by
    have H := small_scaled_step hn hj
    rw [show (2.719:ℝ) = 2719/1000 by norm_num] at H
    linarith only [mul_le_mul_of_nonneg_right H hn'.le,
      show 0 ≤ (n:ℝ)*Real.sin (ang n (j+1))*((n:ℝ)^2-j^2) by positivity]
  apply (mul_le_mul_iff_left₀ hh).mp
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*(h:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (reverse_square he) hc]

theorem reverse_coeff (hn : 256 ≤ n) (hj : j ≤ 49) :
    (0.854 * (0.745 * (n:ℝ)))^j * D n (n-j) ≤ coeff n j * sigma n := by
  have hn' : 0 < n := by omega
  induction j with
  | zero => simp [D_self_sigma hn']
  | succ j ih =>
    let T := 0.854 * (0.745 * (n:ℝ))
    let h := n-(j+1)
    have he : h+j+1 = n := by unfold h; omega
    have hs : 0 < Real.sin (ang n (j+1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by unfold ang; positivity)
        (by linarith [small_angle_bound hn hj,pi_gt_d2])
    have hc : 0 ≤ Real.cos (ang n j) := by
      refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
      nlinarith [small_angle_bound hn (show j ≤ 49 by omega),
        show 0 ≤ ang n j by unfold ang; positivity]
    have hd : 0 < D n h := by unfold D; positivity
    have ht : 0 < T := by unfold T; positivity
    have hq : 0 < 2*(h:ℝ)+1 := by positivity
    have hx := D_step (show h < n by omega)
    rw [show h+1=n-j by omega] at hx
    apply (mul_le_mul_iff_left₀ (mul_pos hs hq)).mp
    calc
      _ = T^j * D n h * (T * Real.sin (ang n (j+1)) * (2*h+1)) := by
        change T^(j+1) * D n h * _ = _
        ring
      _ ≤ T^j * D n h * (Real.cos (ang n j) * ((n:ℝ)^2-h^2)) :=
        mul_le_mul_of_nonneg_left (reverse_step hn (by omega) he) (by positivity)
      _ = T^j * D n (n-j) * (Real.cos (ang n j) * (2*h+1)) := by
        linear_combination -(T^j * Real.cos (ang n j)) * hx
      _ ≤ coeff n j * sigma n * (Real.cos (ang n j) * (2*h+1)) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = _ := by
        linear_combination -(sigma n * (2*(h:ℝ)+1)) * coeff_step (show j < n by omega)

theorem large_reference_lower (hn : 256 ≤ n) (hk : k ≤ n) (hu : n-k ≤ 49) :
    (0.854:ℝ)^(n-k) ≤ reference n k := by
  have hn' : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hd : 0 < D n k := by unfold D; positivity
  have hl := reverse_coeff hn hu
  rw [Nat.sub_sub_self hk, coeff_reflect hn' hk, mul_pow, mul_right_comm] at hl
  have he : (sigma n)^(((n-k:ℕ):ℝ)/n) ≤ (0.745*(n:ℝ))^(n-k) := by
    refine le_trans (Real.rpow_le_rpow hs.le (sigma_upper hn) (by positivity)) ?_
    rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_natCast]
  rw [reference,le_div_iff₀ hd]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs (((n-k:ℕ):ℝ)/n))).mp
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) (hl.trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hs, ← add_div, Nat.cast_sub hk, add_sub_cancel,
    div_self (by positivity : (n:ℝ) ≠ 0), Real.rpow_one]

#print axioms large_reference_lower

end KiwiLean.R411
