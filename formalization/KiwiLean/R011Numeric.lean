import KiwiLean.R011Merge

namespace KiwiLean.R011

/-! The numerical comparison for two exposed affine slices. We compare successive
binomial ratios, so the only closed calculations are the starting inequalities. -/

private theorem shift_one {z : ℚ} {i m : ℕ} (hm : i ≤ m) (h : z * c i < c m) :
    z * c (i+1) < c (m+1) := by
  rw [c_succ i,c_succ m,← mul_assoc]
  refine (mul_lt_mul_of_pos_right h (by positivity)).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (c_pos _).le
  have hp : (i : ℚ) ≤ m := by exact_mod_cast hm
  field_simp
  linarith

private theorem shift_two {z : ℚ} {i m : ℕ} (hm : 2*i+1 ≤ m) (h : z * c i < c m) :
    z * c (i+1) < c (m+2) := by
  rw [c_succ i,c_succ (m+1),c_succ m,← mul_assoc z,mul_assoc (c m)]
  refine (mul_lt_mul_of_pos_right h (by positivity)).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (c_pos _).le
  have hp : 2*(i : ℚ)+1 ≤ m := by exact_mod_cast hm
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℚ) m)]

private theorem compare_small {z : ℚ} {i t b h : ℕ}
    (hi : b ≤ i) (ht : t ≤ i+h) (base : z * c b < c (b+h)) : z * c i < c t := by
  refine lt_of_lt_of_le ?_ (c_antitone ht)
  clear ht
  induction i, hi using Nat.le_induction with
  | base => exact base
  | succ i _ ih =>
    rw [show i+1+h = i+h+1 by omega]
    exact shift_one (by omega) ih

private theorem compare_large {z : ℚ} {i t h : ℕ}
    (hi : 5 ≤ i) (hh : 1 ≤ h) (ht : t ≤ 2*i+h) (base : z * c 5 < c (10+h)) :
    z * c i < c t := by
  refine lt_of_lt_of_le ?_ (c_antitone ht)
  clear ht
  induction i, hi using Nat.le_induction with
  | base => exact base
  | succ i _ ih =>
    rw [show 2*(i+1)+h = 2*i+h+2 by omega]
    exact shift_two (by omega) ih

private theorem compare_pair {i j t : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (ht : t+1 ≤ 2*i+2*j) : 2*c i*c j < c t := by
  apply compare_large (h := 2*i-1) hj (by omega) (by omega)
  rw [mul_right_comm]
  exact compare_large (h := 9) hi (by omega) (by omega) (by decide +kernel)

private theorem f_large {r : ℕ} (hr : 7 ≤ r) : f r = 2*c ((r+2)/2) := by
  rw [f, ite_eq_right (by omega),exposureDensity_eq]
  rfl

private theorem fixed_lt {x y A B : ℚ} {t u : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ A) (yb : y ≤ B)
    (ht : t ≤ u) (base : A*B < 2*c u) : x*y < 2*c t :=
  (mul_le_mul xa yb hy (hx.trans xa)).trans_lt
    (base.trans_le (mul_le_mul_of_nonneg_left (c_antitone ht) (by norm_num)))

private theorem variable_lt {x y A : ℚ} {t i : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ A) (yb : y ≤ 2*c i)
    (h : A*c i < c t) : x*y < 2*c t := by
  apply (mul_le_mul xa yb hy (hx.trans xa)).trans_lt
  linarith only [h]

private theorem large_side {r s t : ℕ} {x y : ℚ}
    (ht : t ≤ r+s+1) (hs : 8 ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ 9/16) (xr : x ≤ f r) (ys : y ≤ f s) :
    x*y < 2*c t := by
  rw [f_large (by omega)] at ys
  by_cases h : r ≤ 6
  · exact variable_lt hx hy xa ys
      (compare_large (h := 6) (by omega) (by omega) (by omega) (by decide +kernel))
  by_cases h' : r = 7
  · subst r
    have low : x ≤ 35/64 := xr.trans (by decide +kernel)
    exact variable_lt hx hy low ys
      (compare_large (h := 7) (by omega) (by omega) (by omega) (by decide +kernel))
  rw [f_large (by omega)] at xr
  exact variable_lt hx hy xr ys (compare_pair (by omega) (by omega) (by omega))

private theorem H_two (a : ℕ) : H a ≤ 3/4 := by
  unfold H
  split_ifs <;> norm_num

private theorem H_three {a : ℕ} (ha : 3 ≤ a) : H a ≤ 5/8 := by
  unfold H
  split_ifs <;> norm_num
  omega

private theorem H_six {a : ℕ} (ha : 6 ≤ a) : H a ≤ 9/16 := by
  unfold H
  split_ifs <;> norm_num <;> omega

private theorem H_nine {a : ℕ} (ha : 9 ≤ a) : H a ≤ 33/64 := by
  unfold H
  split_ifs <;> norm_num <;> omega

/-- After normalization we only need the sum of dimensions, one support bound
on the larger side, and the total codimension of the two free subcubes. -/
private theorem normalized {a b r s t : ℕ} {x y : ℚ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hn : 2*t ≤ a+b+2)
    (hs : 2*t ≤ s+2*a+3) (ht : t ≤ r+s+1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ H a) (yb : y ≤ H b)
    (xr : x ≤ f r) (ys : y ≤ f s) : x*y < 2*c t := by
  by_cases ha' : a = 2
  · have x2 := xa.trans (H_two a)
    by_cases h3 : t ≤ 3
    · exact fixed_lt hx hy x2 (yb.trans (H_two b)) h3 (by decide +kernel)
    by_cases h5 : t ≤ 5
    · exact fixed_lt hx hy x2 (yb.trans (H_three (by omega))) h5 (by decide +kernel)
    by_cases h6 : t ≤ 6
    · exact fixed_lt hx hy x2 (yb.trans (H_six (by omega))) h6 (by decide +kernel)
    rw [f_large (by omega)] at ys
    exact variable_lt hx hy x2 ys
      (compare_small (b := 4) (h := 3) (by omega) (by omega) (by decide +kernel))
  have x3 := xa.trans (H_three (by omega))
  by_cases h8 : t ≤ 8
  · exact fixed_lt hx hy x3 (yb.trans (H_three (by omega))) h8 (by decide +kernel)
  by_cases h5 : a ≤ 5
  · by_cases h12 : t ≤ 12
    · exact fixed_lt hx hy x3 (yb.trans (H_nine (by omega))) h12 (by decide +kernel)
    rw [f_large (by omega)] at ys
    exact variable_lt hx hy x3 ys
      (compare_small (b := 7) (h := 6) (by omega) (by omega) (by decide +kernel))
  have x6 := xa.trans (H_six (by omega))
  have y6 := yb.trans (H_six (by omega))
  by_cases h9 : t ≤ 9
  · exact fixed_lt hx hy x6 y6 h9 (by decide +kernel)
  have y9 := yb.trans (H_nine (by omega))
  by_cases h14 : t ≤ 14
  · exact fixed_lt hx hy x6 y9 h14 (by decide +kernel)
  by_cases h : 8 ≤ s
  · exact large_side ht h hx hy x6 xr ys
  by_cases h' : 8 ≤ r
  · rw [mul_comm x]
    exact large_side (by omega) h' hy hx y6 ys xr
  have x7 : x ≤ 35/64 := xr.trans (by rw [show r = 7 by omega]; decide +kernel)
  exact fixed_lt (u := 15) hx hy x7 y9 (by omega) (by decide +kernel)

/-- For each extra unit of dimension deficit, halve the density on the larger
side and add two to its exposure count. The support bound survives this change. -/
private theorem ordered_strict {a b k r s t : ℕ} {x y : ℚ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k)
    (hn : 2*t ≤ a+b+k+1) (hs : 2 ≤ s)
    (hfb : b ≤ s+a+k) (htop : t ≤ k+r+s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ H a) (yb : y ≤ H b)
    (xr : x ≤ f r) (ys : y ≤ f s) : x*y < 2^k * c t := by
  induction k, hk using Nat.le_induction generalizing b s y with
  | base =>
    rw [pow_one]
    exact normalized ha hab (by omega) (by omega) (by omega) hx hy xa yb xr ys
  | succ k _ ih =>
    have yb' : y/2 ≤ H (b+1) := by
      have low : 1/2 ≤ H (b+1) := by unfold H; split_ifs <;> norm_num
      linarith only [low, yb.trans (H_two b)]
    have ys' : y/2 ≤ f (s+2) := by
      apply le_trans _ (f_merge hs (show 2 ≤ 2 by omega))
      rw [show f 2 = 3/4 by decide +kernel]
      linarith only [hy,ys]
    have h := ih (b := b+1) (s := s+2) (y := y/2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by positivity) yb' ys'
    rw [pow_succ]
    linarith only [h]

theorem numeric_strict (a b k r s t : ℕ) (x y : ℚ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 1 ≤ k) (_ht : 1 ≤ t)
    (hn : 2*t ≤ a+b+k+1) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hfa : a ≤ r+b+k) (hfb : b ≤ s+a+k) (htop : t ≤ k+r+s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xa : x ≤ H a) (yb : y ≤ H b)
    (xr : x ≤ f r) (ys : y ≤ f s) : x*y < 2^k * c t := by
  rcases le_total a b with hab|hba
  · exact ordered_strict ha hab hk hn hs hfb htop hx hy xa yb xr ys
  · rw [mul_comm x]
    exact ordered_strict hb hba hk (by omega) hr hfa (by omega) hy hx yb xa ys xr

#print axioms numeric_strict

end KiwiLean.R011
