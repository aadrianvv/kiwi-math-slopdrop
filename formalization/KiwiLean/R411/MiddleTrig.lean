import KiwiLean.R411.SmallReference

/-! # A trigonometric ratio estimate on the half grid

For x = πt/2 and x ≤ y ≤ π/4 we prove
`sin y (1 - t²) exp(0.16 t²) ≤ y cos x`.
This retains an exponential gain in the direct recurrence bound, which
is useful when the smaller order is comparable to n.
-/

namespace KiwiLean.R411
open Real

private theorem half_cos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.8) :
    1 - x^2/2 + 0.04*x^4 ≤ Real.cos x := by
  let u := x/2
  have hp : 0 ≤ u := by unfold u; positivity
  have hb : u ≤ 0.4 := by unfold u; linarith
  have hs : Real.sin u ≤ u-0.165*u^3 := by
    have hh := le_of_abs_le (Real.sin_bound (show |u| ≤ 1 by rw [abs_of_nonneg hp]; linarith))
    rw [abs_of_nonneg hp] at hh
    have he := mul_le_mul_of_nonneg_right (show u^2 ≤ 0.16 by nlinarith) (pow_nonneg hp 3)
    linarith [pow_nonneg hp 3]
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hp (show u ≤ π by linarith [pi_gt_d2])
  have he := mul_le_mul_of_nonneg_right (show u^2 ≤ 0.16 by nlinarith) (pow_nonneg hp 4)
  have ht := pow_le_pow_left₀ h0 hs 2
  rw [show x = 2*u by unfold u; ring,Real.cos_two_mul_eq_one_sub]
  linarith only [ht,he,pow_nonneg hp 4]

private theorem half_grid_bounds {t x y : ℝ} (ht : 0 ≤ t) (hx : x = π*t/2)
    (hy : x ≤ y) (hu : y ≤ 0.8) :
    1-1.234*t^2+0.243*t^4 ≤ Real.cos x ∧
    Real.sin y ≤ y * (1-0.411*t^2+0.061*t^4) := by
  have hx' : 0 ≤ x := by rw [hx]; positivity
  have hy' := hx'.trans hy
  have hh : x^2 = (π^2/4)*t^2 := by rw [hx]; ring
  have hl : 2.467*t^2 ≤ x^2 := by
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pi_gt_d4]) (sq_nonneg t)
  have hr : x^2 ≤ 2.468*t^2 := by
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pi_lt_d4,pi_pos]) (sq_nonneg t)
  constructor
  · have hq := pow_le_pow_left₀ (by positivity) hl 2
    linarith only [half_cos hx' (hy.trans hu),hr,hq,pow_nonneg ht 4]
  · have h := le_of_abs_le (Real.sin_bound (show |y| ≤ 1 by rw [abs_of_nonneg hy']; linarith))
    rw [abs_of_nonneg hy'] at h
    have hq := pow_le_pow_left₀ (by positivity) hr 2
    have hm : 1-y^2/6+y^4/100 ≤ 1-x^2/6+x^4/100 := by
      have hh := mul_nonneg (show 0 ≤ y^2-x^2 by nlinarith)
        (show 0 ≤ 1/6-(y^2+x^2)/100 by nlinarith)
      linarith only [hh]
    have hn : 1-y^2/6+y^4/100 ≤ 1-0.411*t^2+0.061*t^4 := by
      linarith only [hm,hl,hq,sq_nonneg t,pow_nonneg ht 4]
    linarith only [h,mul_le_mul_of_nonneg_left hn hy']

theorem half_grid_ratio {t x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : x = π*t/2) (hy : x ≤ y) (hu : y ≤ 0.8) :
    Real.sin y * (1-t^2) * Real.exp (0.16*t^2) ≤ y * Real.cos x := by
  obtain ⟨hl,hr⟩ := half_grid_bounds ht hx hy hu
  have hy' : 0 ≤ y := le_trans (show 0 ≤ x by rw [hx]; positivity) hy
  have hs : 0 ≤ 1-t^2 := by nlinarith
  have hc : 0 ≤ Real.cos x := by nlinarith [pow_nonneg ht 4]
  have he : 1-0.16*t^2 ≤ Real.exp (-(0.16*t^2)) := by
    linarith [Real.add_one_le_exp (-(0.16*t^2))]
  have hh : (1-0.411*t^2+0.061*t^4)*(1-t^2) ≤ (1-1.234*t^2+0.243*t^4)*(1-0.16*t^2) := by
    linarith only [mul_le_mul_of_nonneg_right (show t^2 ≤ 1/4 by nlinarith) (sq_nonneg t),
      sq_nonneg t, pow_nonneg ht 6]
  rw [← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_right hr hs) ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left (hh.trans ?_) hy'
  exact mul_le_mul hl he (by nlinarith) hc

theorem middle_grid_step {n j : ℕ} (hj : 2*(j+1) ≤ n) :
    Real.sin (ang n (j+1)) * (1-((j:ℝ)/n)^2) * Real.exp (0.16*((j:ℝ)/n)^2) ≤
      ang n (j+1) * Real.cos (ang n j) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : ((j:ℝ)+1)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    exact_mod_cast (show (j+1)*2 ≤ 1*n by omega)
  refine half_grid_ratio (by positivity) (le_trans ?_ ht)
    (by unfold ang; ring) (by unfold ang; gcongr; omega) ?_
  · gcongr; linarith
  · rw [show ang n (j+1) = ((j:ℝ)+1)/n*(π/2) by unfold ang; push_cast; ring]
    exact (mul_le_mul ht (show π/2 ≤ 3.1416/2 by linarith [pi_lt_d4])
      (by positivity) (by norm_num)).trans (by norm_num)

#print axioms middle_grid_step

end KiwiLean.R411
