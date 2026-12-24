import KiwiLean.R400.FixedMuArcChart
import KiwiLean.R400.FixedMuBEParameter

/-!
# The actual BE endpoint angle and chart-conditional strict bound

The original q in (7.3) is negative.  Its magnitude q₊ is the
positive root used here.  BE (8.2)–(8.3) relate q₊ to the real
part of the first-quadrant endpoint of the centered chart.
The squared endpoint is q₊'s double angle, not its complement.
-/

set_option autoImplicit false

namespace KiwiLean.R400.FixedMuBoundFromChart

open FixedMuArithmetic FixedMuBEParameter FixedMuArcChart UpperExtremal
noncomputable section

private theorem phase_product {a : ℝ} (ha : 1 < a) :
    coveringPhase a * (a + Real.sqrt (a^2 - 1)) = 1 := by
  have rad : 0 ≤ a^2 - 1 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+1 by linarith)]
  unfold coveringPhase
  linear_combination -(Real.sq_sqrt rad)

private theorem phase_between {a : ℝ} (ha : 1 < a) :
    0 < coveringPhase a ∧ coveringPhase a < 1 := by
  have den : 1 < a + Real.sqrt (a^2 - 1) := ha.trans_le
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have denPos : 0 < a + Real.sqrt (a^2 - 1) := zero_lt_one.trans den
  have eq : coveringPhase a = 1 / (a + Real.sqrt (a^2 - 1)) :=
    (eq_div_iff denPos.ne').2 (phase_product ha)
  rw [eq]
  exact ⟨div_pos zero_lt_one denPos, (div_lt_iff₀ denPos).2 (by simpa using den)⟩

/-- Upper endpoint b before the final real disk automorphism, BE (8.2). -/
def slitVertex (a : ℝ) : ℂ := ((-1/a : ℝ) : ℂ) +
  ((Real.sqrt (1 - (1/a)^2) : ℝ) : ℂ) * Complex.I

/-- The absolute cross ratio factor in BE §8 is exactly q₊. -/
theorem slitVertex_cross_ratio {a : ℝ} (ha : 1 < a) :
    ‖(slitVertex a - Complex.I) / (slitVertex a + Complex.I)‖ = coveringPhase a := by
  let b := slitVertex a
  let s := Real.sqrt (a^2 - 1)
  let q := coveringPhase a
  have aPos : 0 < a := by linarith
  have rad : 0 < a^2 - 1 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+1 by linarith)]
  have root : Real.sqrt (1 - (1/a)^2) = s/a := by
    have eq : 1 - (1/a)^2 = (a^2 - 1) / a^2 := by field_simp [aPos.ne']
    rw [eq, Real.sqrt_div rad.le, Real.sqrt_sq aPos.le]
  have br : b.re = -1/a := by simp [b, slitVertex, Complex.add_re, Complex.mul_re]
  have bi : b.im = s/a := by
    simp only [b, slitVertex, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    exact root
  have biPos : 0 < b.im := by rw [bi]; exact div_pos (Real.sqrt_pos.2 rad) aPos
  have normB : Complex.normSq b = 1 := by
    rw [Complex.normSq_apply, br, bi]
    field_simp [aPos.ne']
    have hsq : s^2 = a^2 - 1 := Real.sq_sqrt rad.le
    nlinarith
  have low : Complex.normSq (b - Complex.I) = 2 - 2 * b.im := by
    rw [Complex.normSq_apply] at normB ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
    linarith [show (b.im - 1) * (b.im - 1) = b.im * b.im - 2*b.im + 1 by ring]
  have high : Complex.normSq (b + Complex.I) = 2 + 2 * b.im := by
    rw [Complex.normSq_apply] at normB ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]
    linarith [show (b.im + 1) * (b.im + 1) = b.im * b.im + 2*b.im + 1 by ring]
  have qPos : 0 < q := (phase_between ha).1
  have product : q * (a+s) = 1 := phase_product ha
  have scaled : 2 - 2 * b.im = q^2 * (2 + 2 * b.im) := by
    rw [bi]
    field_simp [aPos.ne']
    have dq : a-s = q := rfl
    linear_combination dq - q*product
  have sqs : ‖b - Complex.I‖^2 = (q * ‖b + Complex.I‖)^2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, low, high, scaled]
  have plusNZ : b + Complex.I ≠ 0 := by
    intro eq
    have im := congrArg Complex.im eq
    rw [Complex.add_im, Complex.I_im, Complex.zero_im] at im
    linarith
  change ‖(b - Complex.I) / (b + Complex.I)‖ = q
  rw [norm_div]
  apply (div_eq_iff (norm_pos_iff.mpr plusNZ).ne').2
  have lhs : 0 ≤ ‖b - Complex.I‖ := norm_nonneg _
  have rhs : 0 ≤ q * ‖b + Complex.I‖ := mul_nonneg qPos.le (norm_nonneg _)
  exact le_antisymm ((sq_le_sq₀ lhs rhs).mp sqs.le) ((sq_le_sq₀ rhs lhs).mp sqs.ge)

/-- Exact half-angle at the first-quadrant endpoint of the centered disk. -/
def phaseAngle (a : ℝ) : ℝ := Real.arccos (coveringPhase a)

/-- The endpoint of the inner arc after *squaring* the centered chart. -/
def beArcEndpoint (a : ℝ) : ℂ := Complex.exp (((2 * phaseAngle a : ℝ) : ℂ) * Complex.I)

theorem phaseAngle_range {a : ℝ} (ha : 1 < a) :
    0 < phaseAngle a ∧ phaseAngle a < Real.pi / 2 :=
  ⟨Real.arccos_pos.mpr (phase_between ha).2, Real.arccos_lt_pi_div_two.mpr (phase_between ha).1⟩

theorem beArcEndpoint_unit (a : ℝ) : ‖beArcEndpoint a‖ = 1 := by
  simp [beArcEndpoint, Complex.norm_exp, Complex.mul_re]

theorem beArcEndpoint_upper {a : ℝ} (ha : 1 < a) : 0 < (beArcEndpoint a).im := by
  rw [beArcEndpoint, Complex.exp_ofReal_mul_I_im]
  obtain ⟨pos, small⟩ := phaseAngle_range ha
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem beArcEndpoint_arccos {a : ℝ} (ha : 1 < a) :
    Real.arccos (beArcEndpoint a).re = 2 * phaseAngle a := by
  rw [beArcEndpoint, Complex.exp_ofReal_mul_I_re]
  obtain ⟨pos, small⟩ := phaseAngle_range ha
  exact Real.arccos_cos (by linarith) (by linarith)

theorem slitParameter_of_phaseAngle {a : ℝ} (ha : 1 < a) :
    slitParameter (phaseAngle a / Real.pi) = a := by
  let q := coveringPhase a
  have qPos : 0 < q := (phase_between ha).1
  have dq : a - Real.sqrt (a^2 - 1) = q := rfl
  have phaseEq : 2*a*q = 1 + q^2 := by
    linear_combination phase_product ha + q*dq
  have cosEq : Real.cos (phaseAngle a) = q :=
    Real.cos_arccos (by linarith) (phase_between ha).2.le
  have beta : Real.pi * (phaseAngle a / Real.pi) = phaseAngle a := by
    field_simp [Real.pi_ne_zero]
  rw [slitParameter, beta, cosEq]
  field_simp [qPos.ne']
  linear_combination -phaseEq

/-- Strict R400 numerical bound from only the centered conformal
arc chart with the actual BE endpoint. Dirichlet data and its
center normalization are consequences, not supplied assumptions.
The geometric construction and extremal characterization of that
chart are not claimed by this theorem. -/
theorem coveringParameter_lt_one_div_39_of_BE_chart {a : ℝ} (ha : 1 < a)
    {v : ℂ → ℂ} (chart : SquaredArcChart (beArcEndpoint a) v) :
    coveringParameter a < 1 / 39 := by
  let omega := phaseAngle a / Real.pi
  obtain ⟨anglePos, angleSmall⟩ := phaseAngle_range ha
  have omegaPos : 0 < omega := div_pos anglePos Real.pi_pos
  have omegaSmall : omega < 1/2 := (div_lt_iff₀ Real.pi_pos).2 (by linarith)
  have cmp := center_comparison_of_chart (beArcEndpoint_unit a) (beArcEndpoint_upper ha) chart
  rw [beArcEndpoint_arccos ha] at cmp
  have cancel : 2 * phaseAngle a / (2 * Real.pi) = omega := by
    unfold omega
    field_simp [Real.pi_ne_zero]
  rw [cancel] at cmp
  rw [← slitParameter_of_phaseAngle ha]
  exact coveringParameter_lt_of_comparison omega omegaPos omegaSmall cmp

end
end KiwiLean.R400.FixedMuBoundFromChart
