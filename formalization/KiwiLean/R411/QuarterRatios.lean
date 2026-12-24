import KiwiLean.R411.SmallReference

/-! # Adjacent coefficient ratios at small derivative orders

The difference of consecutive ratios has a single sine in the numerator
after clearing the two cosines. This keeps the square-root correction in
the fractional test bounded uniformly in the derivative order.
-/
namespace KiwiLean.R411.Quarter

open Real
variable {n k : ℕ}

private theorem cos_lower (hn : 100 ≤ n) (hk : 4*k ≤ n) :
    0.922 ≤ Real.cos (ang n k) := by
  have hx : 0 ≤ ang n k := by unfold ang; positivity
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  nlinarith [quarter_angle_bound hn hk]

private theorem ratio_eq (hn : 100 ≤ n) (hk : 4*k ≤ n) :
    coeff n k / coeff n (k+1) = Real.sin (ang n (k+1)) / Real.cos (ang n k) := by
  have h := coeff_step (show k < n by omega)
  rw [div_eq_div_iff (coeff_pos (show k+1 ≤ n by omega)).ne'
    (show Real.cos (ang n k) ≠ 0 by linarith [cos_lower hn hk])]
  exact h.symm.trans (mul_comm _ _)

private theorem small_angle_scaled (hn : 100 ≤ n) (k : ℕ) :
    1.57 * k ≤ ang n k * n ∧ ang n k * n ≤ 1.571 * k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show ang n k * n = (k:ℝ) * π / 2 by unfold ang; field_simp]
  constructor <;> nlinarith [pi_gt_d2, pi_lt_d4]

theorem small_ratio_bounds (hn : 100 ≤ n) (hk : 4*k ≤ n) (hp : 0 < k) :
    let R := coeff n (k-1) / coeff n k
    1.52 * (k:ℝ) ≤ R * n ∧ R * n ≤ 1.71 * k := by
  have eq := ratio_eq hn (show 4*(k-1) ≤ n by omega)
  rw [Nat.sub_add_cancel hp] at eq
  dsimp only
  rw [eq,div_mul_eq_mul_div]
  have hl := cos_lower hn (show 4*(k-1) ≤ n by omega)
  have hc : 0 < Real.cos (ang n (k-1)) := by linarith
  have hx : 0 ≤ ang n k := by unfold ang; positivity
  have hu : (ang n k)^2 ≤ 0.156 := by nlinarith [quarter_angle_bound hn hk]
  have hs : 0.974 * ang n k ≤ Real.sin (ang n k) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube hx)
    nlinarith [mul_le_mul_of_nonneg_left hu hx]
  obtain ⟨hl',hu'⟩ := small_angle_scaled hn k
  rw [le_div_iff₀ hc, div_le_iff₀ hc]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
      Real.cos_le_one (ang n (k-1))]
  · nlinarith [mul_le_mul_of_nonneg_right (Real.sin_le hx) (Nat.cast_nonneg (α := ℝ) n)]

theorem small_ratio_difference (hn : 100 ≤ n) (hk : 4*k ≤ n) (hp : 0 < k) :
    coeff n k / coeff n (k+1) - coeff n (k-1) / coeff n k ≤ 0.0185 := by
  have eq := ratio_eq hn (show 4*(k-1) ≤ n by omega)
  rw [Nat.sub_add_cancel hp] at eq
  rw [eq, ratio_eq hn hk]
  have hl := cos_lower hn (show 4*(k-1) ≤ n by omega)
  have hu := cos_lower hn hk
  have hc : 0 < Real.cos (ang n (k-1)) := by linarith
  have hc' : 0 < Real.cos (ang n k) := by linarith
  have he : ang n (k+1) - ang n (k-1) = π / n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold ang
    rw [Nat.cast_add, Nat.cast_sub hp, Nat.cast_one]
    field_simp
    ring
  have hf : ang n (k+1) + ang n (k-1) = ang n k + ang n k := by
    unfold ang
    rw [Nat.cast_add, Nat.cast_sub hp, Nat.cast_one]
    ring
  have h := Real.two_mul_sin_mul_cos (ang n (k+1)) (ang n (k-1))
  have g := Real.two_mul_sin_mul_cos (ang n k) (ang n k)
  rw [he, hf] at h
  rw [sub_self, sin_zero] at g
  have ht : Real.sin (π/n) ≤ 3.1416/100 := by
    refine le_trans (Real.sin_le (by positivity)) ?_
    have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
    gcongr
    exact pi_lt_d4.le
  rw [div_sub_div _ _ hc'.ne' hc.ne', div_le_iff₀ (mul_pos hc' hc)]
  linarith only [h,g,ht,mul_le_mul hu hl (by norm_num) hc'.le]

theorem small_correction (hn : 100 ≤ n) (hk : 4*k ≤ n) (hp : 0 < k) :
    let R := coeff n (k-1) / coeff n k
    let S := coeff n k / coeff n (k+1)
    0.945 ≤ 1 - 4*√(0.1*(S-R)/(1+0.1*S))/π := by
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  have hs : 0 < S := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hx : S-R ≤ 0.0185 := small_ratio_difference hn hk hp
  have hy : √(0.1*(S-R)/(1+0.1*S)) ≤ 0.0431 := by
    rw [Real.sqrt_le_iff, div_le_iff₀ (by positivity)]
    constructor <;> linarith
  change 0.945 ≤ 1 - 4*√(0.1*(S-R)/(1+0.1*S))/π
  rw [le_sub_comm, div_le_iff₀ Real.pi_pos]
  linarith [pi_gt_d2]

#print axioms small_ratio_bounds
#print axioms small_correction

end KiwiLean.R411.Quarter
