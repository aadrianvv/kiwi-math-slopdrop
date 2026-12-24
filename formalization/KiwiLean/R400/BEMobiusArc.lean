import KiwiLean.R400.FixedMuBoundFromChart

/-!
# Exact separation of the two arcs by the centered disk shift

For a point t of the unit circle, put r = Re t. Under the disk
shift by μ the real coordinate becomes (r+q)/(1+qr). Comparison
with ±q then reduces to the sign of r and 1+ar, respectively.
-/

namespace KiwiLean.R400.BEMobiusArc

open Complex UpperExtremal FixedMuBoundFromChart
noncomputable section

theorem phase_bounds {a : ℝ} (ha : 1 < a) :
    0 < coveringPhase a ∧ coveringPhase a < 1 :=
  ⟨Real.arccos_lt_pi_div_two.mp (phaseAngle_range ha).2,
    Real.arccos_pos.mp (phaseAngle_range ha).1⟩

private theorem phase_eq {a : ℝ} (ha : 1 < a) :
    2*a*coveringPhase a = 1 + (coveringPhase a)^2 := by
  have rad : 0 ≤ a^2 - 1 := by nlinarith
  unfold coveringPhase
  linear_combination -(Real.sq_sqrt rad)

theorem shift_eq {a : ℝ} (ha : 1 < a) :
    2 * coveringParameter a = coveringPhase a * (1 + coveringParameter a^2) := by
  obtain ⟨pos, lt⟩ := phase_bounds ha
  have rad : 0 ≤ 1 - coveringPhase a^2 := by nlinarith
  have e := Real.sq_sqrt rad
  unfold coveringParameter
  field_simp
  linear_combination -e

theorem denom {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    1 + (μ:ℂ)*t ≠ 0 := by
  have small : ‖(μ:ℂ)*t‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos lo]
    nlinarith
  intro eq
  have bad : (μ:ℂ)*t = -1 := by linear_combination eq
  simp [bad] at small

private theorem real_shift {a : ℝ} (ha : 1 < a) {t : ℂ} (unit : ‖t‖ = 1) :
    let q := coveringPhase a
    let s := sourceShift (coveringParameter a) t
    ‖s‖ = 1 ∧ s.re = (t.re + q)/(1 + q*t.re) := by
  let μ := coveringParameter a
  let q := coveringPhase a
  obtain ⟨lo, hi⟩ := coveringParameter_bounds ha
  have relation : 2*μ = q*(1+μ^2) := shift_eq ha
  have circle : t.re*t.re + t.im*t.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, unit, one_pow]
  have dpos := normSq_pos.mpr (denom lo hi unit.le)
  have dn : normSq (1+(μ:ℂ)*t) = (1+μ^2) * (1+q*t.re) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im, ofReal_re, ofReal_im]
    linear_combination μ^2*circle + t.re*relation
  have np : normSq (t + (μ:ℂ)) = normSq (1+(μ:ℂ)*t) := by
    rw [dn]
    simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    linear_combination circle + t.re*relation
  constructor
  · have square : ‖sourceShift μ t‖^2 = 1 := by
      rw [Complex.sq_norm, sourceShift, normSq_div, np, div_self dpos.ne']
    change ‖sourceShift μ t‖ = 1
    nlinarith [norm_nonneg (sourceShift μ t)]
  · change (sourceShift μ t).re = (t.re+q)/(1+q*t.re)
    rw [sourceShift, div_re, dn]
    have num :
        (t + (μ:ℂ)).re * (1+(μ:ℂ)*t).re + (t + (μ:ℂ)).im * (1+(μ:ℂ)*t).im =
          (1+μ^2) * (t.re+q) := by
      simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, ofReal_re, ofReal_im]
      linear_combination μ*circle + relation
    rw [← add_div, num, mul_div_mul_left _ _ (by positivity : 1+μ^2 ≠ 0)]

private theorem compare_shift {a q r : ℝ} (pos : 0 < q) (small : q < 1)
    (phase : 2*a*q = 1+q^2) (hr : -1 ≤ r) :
    let y := (r+q)/(1+q*r)
    (r < 0 → 0 < 1+a*r → y^2 < q^2) ∧
    (0 < r ∨ 1+a*r < 0 → q^2 < y^2) := by
  have dp : 0 < 1+q*r := by nlinarith
  have k : 0 < 1-q^2 := by nlinarith
  let y := (r+q)/(1+q*r)
  have eq : r+q+q*(1+q*r) = 2*q*(1+a*r) := by
    linear_combination -r * phase
  constructor
  · intro hn hp
    have low : -q < y := (lt_div_iff₀ dp).mpr (by linarith [mul_pos pos hp])
    have high : y < q := (div_lt_iff₀ dp).mpr (by linarith [mul_neg_of_neg_of_pos hn k])
    change y^2 < q^2
    nlinarith [mul_pos (sub_pos.mpr high) (show 0 < q+y by linarith)]
  · rintro (right | left)
    · have h : q < y := (lt_div_iff₀ dp).mpr (by linarith [mul_pos right k])
      change q^2 < y^2
      nlinarith
    · have h : y < -q := (div_lt_iff₀ dp).mpr (by linarith [mul_neg_of_pos_of_neg pos left])
      change q^2 < y^2
      nlinarith

theorem arcs {a : ℝ} (ha : 1 < a) {t : ℂ} (unit : ‖t‖ = 1) {x : ℝ}
    (large : 1 ≤ |x|) (real : t.re = x⁻¹) :
    let v := (sourceShift (coveringParameter a) t)^2
    let p := beArcEndpoint a
    ‖v‖ = 1 ∧ (x < -a → v.re < p.re) ∧ (-a < x → p.re < v.re) := by
  let q := coveringPhase a
  let s := sourceShift (coveringParameter a) t
  obtain ⟨norm, eq⟩ := real_shift ha unit
  obtain ⟨lo, hi⟩ := phase_bounds ha
  have bound : -1 ≤ t.re := by
    linarith [abs_re_le_norm t, neg_abs_le t.re]
  have hr := compare_shift lo hi (phase_eq ha) bound
  have vp : (s^2).re = 2*s.re^2 - 1 := by
    have c : s.re*s.re+s.im*s.im = 1 := by rw [← normSq_apply, ← Complex.sq_norm, norm, one_pow]
    rw [pow_two, mul_re]
    nlinarith
  have pp : (beArcEndpoint a).re = 2*q^2-1 := by
    rw [beArcEndpoint, exp_ofReal_mul_I_re, Real.cos_two_mul, phaseAngle,
      Real.cos_arccos (by linarith) hi.le]
  have nz : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le large)
  have sum : 1 + a*t.re = (x+a)/x := by
    rw [real]
    field_simp
  refine ⟨by rw [norm_pow, norm, one_pow], ?_, ?_⟩
  · intro left
    have neg : x < 0 := by linarith
    have h := hr.1 (by rw [real]; exact inv_lt_zero.mpr neg)
      (by rw [sum]; exact div_pos_of_neg_of_neg (by linarith) neg)
    change (s^2).re < (beArcEndpoint a).re
    rw [vp, pp, eq]
    change 2 * ((t.re+q)/(1+q*t.re))^2 - 1 < _
    linarith
  · intro right
    have h := hr.2 (by
      rcases lt_or_gt_of_ne nz with neg | pos
      · right
        rw [sum]
        exact div_neg_of_pos_of_neg (by linarith) neg
      · left
        rw [real]
        exact inv_pos.mpr pos)
    change (beArcEndpoint a).re < (s^2).re
    rw [vp, pp, eq]
    change _ < 2 * ((t.re+q)/(1+q*t.re))^2 - 1
    linarith

end
end KiwiLean.R400.BEMobiusArc
