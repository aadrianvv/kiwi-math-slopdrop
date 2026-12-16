import KiwiLean.R199.CrossingEarlyAverage

/-!
# A uniform gap in the large-tau regime

After 2a the crude positive upper bound 1/2 has an excess of area
less than 0.005 over 2 log t. This suffices up to c=1.38.
-/

namespace KiwiLean.R199.Crossing.Sample

open Real MeasureTheory
noncomputable section

variable {h : Sign} {y e : ℝ}

private theorem middle (s : Sample h y e) :
    (∫ t in 2*a..c, mag h y t) ≤ J c - J (2*a) + 0.005 + 3*e := by
  have up := zero_lt_one.trans one_two_a
  have cp := up.trans two_a_c
  have bound (t : ℝ) (lo : 2*a ≤ t) (hi : t ≤ c) :
      mag h y t ≤ 2*log t + max 0 (0.114-(7/5)*(t-2*a)) + 3*e := by
    have l := one_two_a.le.trans lo
    have u := hi.trans (c_b.trans b_two).le
    apply abs_le.mpr
    constructor
    · linarith [(s.range t l u).1,s.ep,le_max_left (0:ℝ) (0.114-(7/5)*(t-2*a))]
    · linarith [s.upper_guard l u,log_middle lo hi,le_max_right (0:ℝ) (0.114-(7/5)*(t-2*a))]
  have est := triangle_area up two_a_c.le (by norm_num : (0:ℝ) ≤ 0.114)
    (by norm_num : (0:ℝ) < 7/5) (mag_int s.hy h up.le cp.le) bound
  have width : c-2*a ≤ 1 := by linarith [one_two_a,c_b,b_two]
  norm_num at est
  linarith [mul_le_mul_of_nonneg_right width s.ep.le]

theorem coarse (s : Sample h y e) (high : 3/10 ≤ tau (marks h y) y) :
    (∫ t in 0..c, mag h y t) ≤ c*hallD-1/10000+10*e := by
  have pos := zero_lt_one.trans one_two_a
  have gap : 0.774 + J c ≤ c*hallD - 1/10000 := by
    have lp := log_c
    unfold J
    unfold c at lp ⊢
    linarith [hallD_precise]
  rw [← intervalIntegral.integral_add_adjacent_intervals (mag_int s.hy h le_rfl pos.le)
    (mag_int s.hy h pos.le (pos.trans two_a_c).le)]
  linarith only [s.early_coarse high,s.middle,gap,s.ep]

end
end KiwiLean.R199.Crossing.Sample
