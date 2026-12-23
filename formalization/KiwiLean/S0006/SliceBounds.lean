import KiwiLean.S0006.Peaks

/-! Explicit rational bands for S0006.  These bounds give a direct volume
comparison proof of latitude concentration, without spherical densities. -/
namespace KiwiLean.S0006

noncomputable abbrev highSq : ℝ := 25/24-1/2400
noncomputable abbrev lowSq : ℝ := 25/24-1/10000

lemma highSq_pos : 0 < highSq := by norm_num [highSq]
lemma lowSq_pos : 0 < lowSq := by norm_num [lowSq]
lemma highSq_lt_lowSq : highSq < lowSq := by norm_num [highSq,lowSq]

lemma height_bound (z : ℝ) (hz : 0 ≤ sliceRadiusSq z) : |z| ≤ 5/2 := by
  have h := slice_peak_identity z
  have hs := Real.sq_sqrt (show 0 ≤ 1+(12/5:ℝ)*z^2 by positivity)
  have hs₀ := Real.sqrt_nonneg (1+(12/5:ℝ)*z^2)
  have hu : Real.sqrt (1+(12/5:ℝ)*z^2) ≤ 4 := by
    by_contra! h'
    nlinarith [mul_pos (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)-4 by linarith)
      (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)+1 by linarith)]
  apply abs_le.mpr
  constructor <;> by_contra! hz' <;>
    nlinarith [mul_nonneg hs₀ (show 0 ≤ 4-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith),
      mul_nonneg (show 0 ≤ 4-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)
        (show 0 ≤ 4+Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)]

/-- Outside the two peak intervals for the chosen rational center h=3/4,
the radius squared is bounded below its maximum by 1/2400. -/
theorem slice_outside_gap (z : ℝ) (hz : |z| ≤ 27/40 ∨ 33/40 ≤ |z|) :
    sliceRadiusSq z ≤ highSq := by
  have h := slice_peak_identity z
  have hs := Real.sq_sqrt (show 0 ≤ 1+(12/5:ℝ)*z^2 by positivity)
  have hs₀ := Real.sqrt_nonneg (1+(12/5:ℝ)*z^2)
  have hza := sq_abs z
  rcases hz with h₁ | h₂
  · have hs' : Real.sqrt (1+(12/5:ℝ)*z^2) ≤ 29/20 := by
      have hz2 : z^2 ≤ (27/40:ℝ)^2 := by
        rw [← hza]; exact pow_le_pow_left₀ (abs_nonneg z) h₁ 2
      by_contra! hh
      nlinarith [mul_pos (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)-29/20 by linarith)
        (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)+29/20 by linarith)]
    unfold highSq
    nlinarith [mul_nonneg (show 0 ≤ 29/20-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)
      (show 0 ≤ 31/20-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)]
  · have hs' : 31/20 ≤ Real.sqrt (1+(12/5:ℝ)*z^2) := by
      have hz2 : (33/40:ℝ)^2 ≤ z^2 := by
        rw [← hza]; exact pow_le_pow_left₀ (by norm_num) h₂ 2
      by_contra! hh
      nlinarith [mul_pos (show 0 < 31/20-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)
        (show 0 < 31/20+Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)]
    unfold highSq
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (1+(12/5:ℝ)*z^2)-31/20 by linarith)
      (show 0 ≤ Real.sqrt (1+(12/5:ℝ)*z^2)-29/20 by linarith)]

/-- A fixed positive-length subinterval of the positive peak band has a
strictly larger transverse radius than either tail region. -/
theorem slice_inside_gap (z : ℝ) (hl : (71/100:ℝ) ≤ z) (hu : z ≤ 73/100) :
    lowSq ≤ sliceRadiusSq z := by
  have h := slice_peak_identity z
  have hs := Real.sq_sqrt (show 0 ≤ 1+(12/5:ℝ)*z^2 by positivity)
  have hs₀ := Real.sqrt_nonneg (1+(12/5:ℝ)*z^2)
  have hzlo : (71/100:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hzhi : z^2 ≤ (73/100:ℝ)^2 := pow_le_pow_left₀ (by linarith) hu 2
  have hsl : 37/25 ≤ Real.sqrt (1+(12/5:ℝ)*z^2) := by
    by_contra! hh
    nlinarith [mul_pos (show 0 < 37/25-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)
      (show 0 < 37/25+Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)]
  have hsu : Real.sqrt (1+(12/5:ℝ)*z^2) ≤ 38/25 := by
    by_contra! hh
    nlinarith [mul_pos (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)-38/25 by linarith)
      (show 0 < Real.sqrt (1+(12/5:ℝ)*z^2)+38/25 by linarith)]
  unfold lowSq
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (1+(12/5:ℝ)*z^2)-37/25 by linarith)
    (show 0 ≤ 38/25-Real.sqrt (1+(12/5:ℝ)*z^2) by linarith)]

/-- Bad latitude selects a still smaller subset of each transverse slice;
either the height is outside the main bands, or its transverse radius is
bounded by sqrt(5/4)|z| inside them. -/
theorem bad_latitude_slice (z v : ℝ) (hv : v ≤ sliceRadiusSq z)
    (hbad : (4/9:ℝ)*(z^2+v) ≤ z^2) : v ≤ highSq := by
  by_cases hz : 33/40 ≤ |z|
  · exact hv.trans (slice_outside_gap z (Or.inr hz))
  · have hza : z^2 ≤ (33/40:ℝ)^2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) (le_of_lt (lt_of_not_ge hz)) 2
    unfold highSq
    linarith

end KiwiLean.S0006
