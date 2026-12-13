import KiwiLean.P4b.SmallLag

/-! Strict decorrelation at positive lags, proved directly from the
scalar formula without assuming a spectral representation. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

private theorem deficit {h y : ℝ} (hh : 0 < h) (hh' : h < 1)
    (hy : 0 < y) (hy' : y < 1) :
    0 < (1-y*y^h)^2 - ((1-y)*(1-y)^h)^2 - 2*(1+h)*y*(1-y^h)^2 := by
  have ha := Real.self_lt_rpow_of_lt_one hy hy' hh'
  have ha' := Real.rpow_lt_one hy.le hy' hh
  have hb := Real.self_le_rpow_of_le_one (sub_pos.mpr hy').le
    (show 1-y ≤ 1 by linarith) hh'.le
  have hb' : (1-y)^h ≤ 1-h*y := by
    simpa [sub_eq_add_neg] using rpow_one_add_le_one_add_mul_self
      (show -1 ≤ -y by linarith) hh.le hh'.le
  have hv : (1+h)*y*(1-y^h) ≤ 1-y*y^h - (1-y)*(1-y)^h := by
    linarith only [mul_le_mul_of_nonneg_left hb' (sub_pos.mpr hy').le,
      mul_lt_mul_of_pos_left ha (mul_pos hh hy)]
  have hw : 2*(1-y^h) < 1-y*y^h + (1-y)*(1-y)^h := by
    linarith only [mul_le_mul_of_nonneg_left hb (sub_pos.mpr hy').le,
      mul_lt_mul_of_pos_left ha (show 0 < 2-y by linarith)]
  have hp := sub_pos.mpr ha'
  have hs := mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hv hw
    (show 0 < (1+h)*y*(1-y^h) by positivity) ((show 0 < 2*(1-y^h) by positivity).trans hw).le
  linarith only [hs]

set_option maxHeartbeats 600000 in
theorem R_lt_one {h t : ℝ} (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) :
    R h t < 1 := by
  let y := mode (-1) t
  have hy : 0 < y := mode_pos _ _
  have hy' : y < 1 := mode_lt_one ht
  have he : mode (-h) t = y^h := by
    unfold y mode
    rw [← Real.exp_mul, show -1*t*h = -h*t by ring]
  have hs : mode (-(1+h)) t = y*y^h := by
    rw [← he]
    unfold y
    rw [← mode_sum, show -1 + -h = -(1+h) by ring]
  have ha : y*y^h*mode (1+h) t = 1 := by
    rw [← hs, ← mode_sum, neg_add_cancel]
    simp [mode]
  have hb : (1-y)^(2+2*h) = ((1-y)*(1-y)^h)^2 := by
    rw [show 2+2*h = (1+h)*2 by ring, Real.rpow_mul (sub_pos.mpr hy').le,
      Real.rpow_two, add_comm, Real.rpow_add_one (sub_pos.mpr hy').ne', mul_comm]
  have hx : 0 < y*y^h*(2+4*h) := by positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_left hx, R_tail hh, he, hs]
  unfold tailTerm tailPower
  change 0 < y*y^h*(2+4*h)*(1-((2+2*h)*y^h-y*y^h +
    mode (1+h) t * ((1-y)^(2+2*h)-1+(2+2*h)*y))/(2+4*h))
  rw [hb]
  rw [mul_sub, mul_one, mul_assoc (y*y^h) (2+4*h), mul_div_cancel₀ _ (by positivity)]
  have hz := congrArg (· * (((1-y)*(1-y)^h)^2 - 1 + (2+2*h)*y)) ha
  linarith only [hz, deficit hh hh' hy hy']

theorem gap_pos {h t : ℝ} (hh : 0 < h) (hh' : h < 1) (ht : 0 ≤ t) :
    0 < gapQuot h t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [gap_origin hh]
    nlinarith
  have he := sub_pos.mpr (R_lt_one hh hh' ht)
  rw [gap_identity hh ht.le] at he
  exact pos_of_mul_pos_right he (sq_nonneg t)

#print axioms R_lt_one
#print axioms gap_pos
end
end KiwiLean.P4b
