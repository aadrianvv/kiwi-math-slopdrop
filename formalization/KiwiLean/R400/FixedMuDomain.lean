module

public import KiwiLean.R400.FixedMuBarrier
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-! The exact transformed region of FIXED-COUNTS.md §6 and a logarithmic
auxiliary barrier that goes to infinity at each of the two deleted ends. -/

namespace KiwiLean.R400.FixedMuDomain

open Set InnerProductSpace
open FixedMuBarrier
noncomputable section

def modelDomain : Set ℂ :=
  {z | z ≠ 0 ∧ 0 < z.re ∧ z.re < 1 ∧ (involution z).re < 1}

/-- The three finite boundary edges are included, but zero is not. -/
def closedModel : Set ℂ :=
  {z | z ≠ 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 ∧ (involution z).re ≤ 1}

theorem model_subset_closed : modelDomain ⊆ closedModel :=
  fun _ h => ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem involution_analyticAt {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ involution z := by
  unfold involution
  exact analyticAt_const.div (analyticAt_const.mul analyticAt_id)
    (mul_ne_zero (by norm_num) hz)

theorem model_open : IsOpen modelDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  have reCont : ContinuousAt (fun z : ℂ => z.re) z := Complex.continuous_re.continuousAt
  have qCont : ContinuousAt (Complex.re ∘ involution) z :=
    Complex.continuous_re.continuousAt.comp (involution_analyticAt h.1).continuousAt
  have h0 : ∀ᶠ w in nhds z, w ≠ (0 : ℂ) := isOpen_ne.mem_nhds h.1
  have h1 : ∀ᶠ w in nhds z, 0 < w.re ∧ w.re < 1 :=
    reCont (isOpen_Ioo.mem_nhds ⟨h.2.1, h.2.2.1⟩)
  have h2 : ∀ᶠ w in nhds z, (involution w).re < 1 :=
    qCont (isOpen_Iio.mem_nhds h.2.2.2)
  filter_upwards [h0, h1, h2] with w a b c using ⟨a, b.1, b.2, c⟩

theorem involution_re (z : ℂ) : (involution z).re = z.re / (2 * Complex.normSq z) := by
  have rewrite : involution z = z⁻¹ / 2 := by
    unfold involution
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  rw [rewrite, Complex.div_ofNat_re, Complex.inv_re, div_div]
  ring_nf

theorem involution_norm (z : ℂ) : ‖involution z‖ = 1 / (2 * ‖z‖) := by
  rw [involution, norm_div, norm_one, norm_mul]
  norm_num

theorem center_in_model : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ∈ modelDomain := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lt : Real.sqrt 2 / 2 < 1 := by nlinarith
  have hcenter : 0 < Real.sqrt 2 / 2 := by positivity
  have z0 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcenter.ne'
  have fix : involution ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    unfold involution
    have hsC : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast hs
    have hpC : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp [hpC]
    linear_combination -hsC
  refine ⟨z0, ?_, ?_, ?_⟩
  · change 0 < Real.sqrt 2 / 2
    exact hcenter
  · simpa using lt
  · rw [fix]
    simpa using lt

private theorem pole_factors {a : ℝ} {z : ℂ} (ha : 1 < a)
    (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    z - (a : ℂ) ≠ 0 ∧ z + (a : ℂ) ≠ 0 := by
  constructor <;> intro zero <;> have r := congrArg Complex.re zero
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at r
    linarith
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at r
    linarith

private theorem poleTerm_analyticAt {a : ℝ} {z : ℂ} (ha : 1 < a)
    (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : AnalyticAt ℂ (poleTerm a) z := by
  rcases pole_factors ha h0 h1 with ⟨minus, plus⟩
  have denominator : z^2 - (a : ℂ)^2 ≠ 0 := by
    rw [show z^2 - (a : ℂ)^2 = (z - (a : ℂ)) * (z + (a : ℂ)) by ring]
    exact mul_ne_zero minus plus
  unfold poleTerm
  exact analyticAt_id.div ((analyticAt_id.pow 2).sub analyticAt_const) denominator

private theorem sourceU_analyticAt {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    AnalyticAt ℂ sourceU z := by
  unfold sourceU
  have first := poleTerm_analyticAt (a := 3/2) (by norm_num) h0 h1
  have second := poleTerm_analyticAt (a := 2) (by norm_num) h0 h1
  exact (((analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul first)).add
    (analyticAt_const.mul second)).div_const

private theorem q_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : 0 ≤ (involution z).re := by
  rw [involution_re]
  exact div_nonneg h (mul_nonneg (by norm_num) (Complex.normSq_nonneg z))

private theorem sourceW_analyticReal {z : ℂ} (h : z ∈ closedModel) :
    AnalyticAt ℂ (fun w => sourceU w + sourceU (involution w)) z :=
  (sourceU_analyticAt h.2.1 h.2.2.1).add
    ((sourceU_analyticAt (q_re_nonneg h.2.1) h.2.2.2).comp (involution_analyticAt h.1))

theorem sourceW_harmonicAt {z : ℂ} (h : z ∈ closedModel) : HarmonicAt sourceW z :=
  (sourceW_analyticReal h).harmonicAt.comp_CLM Complex.reCLM

theorem sourceW_continuousOn_closed : ContinuousOn sourceW closedModel :=
  fun _z hz => (Complex.continuous_re.continuousAt.comp
    (sourceW_analyticReal hz).continuousAt).continuousWithinAt

theorem sourceW_inner_le_one {z : ℂ} (hz : z ≠ 0)
    (edge : z.re = 1 ∨ (involution z).re = 1) : sourceW z ≤ 1 := by
  have bound (v : ℂ) (hv : v.re = 1) : sourceW v ≤ 1 := by
    have point : v = boundaryPoint v.im := by
      apply Complex.ext
      · simpa [boundaryPoint, Complex.mul_re] using hv
      · simp [boundaryPoint, Complex.mul_im]
    simpa only [← point] using (sourceW_boundary_lt_one v.im).le
  rcases edge with first | other
  · exact bound z first
  · rw [← sourceW_involution hz]
    exact bound _ other

private theorem poleTerm_re_zero {a : ℝ} {z : ℂ} (h : z.re = 0) :
    (poleTerm a z).re = 0 := by
  rw [poleTerm, Complex.div_re]
  have imZero : (z ^ 2 - (a : ℂ)^2).im = 0 := by
    simp [pow_two, Complex.sub_im, Complex.mul_im, h]
  simp [h, imZero]

theorem sourceW_outer_zero {z : ℂ} (h : z.re = 0) : sourceW z = 0 := by
  have qz : (involution z).re = 0 := by rw [involution_re, h, zero_div]
  simp [sourceW, Complex.add_re, sourceU_re, h, qz, poleTerm_re_zero h, poleTerm_re_zero qz]

private theorem poleTerm_norm_le_two {a : ℝ} {z : ℂ} (ha : (3:ℝ)/2 ≤ a)
    (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : ‖poleTerm a z‖ ≤ 2 := by
  rcases pole_factors (a := a) (by linarith) h0 h1 with ⟨minus, plus⟩
  have mn : (1:ℝ)/2 ≤ ‖z - (a : ℂ)‖ := by
    have t := Complex.abs_re_le_norm (z - (a : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, abs_of_neg (by linarith)] at t
    linarith
  have pn : (1:ℝ) ≤ ‖z + (a : ℂ)‖ := by
    have t := Complex.abs_re_le_norm (z + (a : ℂ))
    rw [Complex.add_re, Complex.ofReal_re, abs_of_nonneg (by linarith)] at t
    linarith
  have split : poleTerm a z = (1/(z-(a:ℂ)) + 1/(z+(a:ℂ))) / 2 := by
    rw [poleTerm, show z^2 - (a : ℂ)^2 = (z - (a : ℂ)) * (z + (a : ℂ)) by ring]
    field_simp [minus, plus]
    ring
  rw [split, norm_div]
  have tri := norm_add_le (1/(z-(a:ℂ))) (1/(z+(a:ℂ)))
  simp only [norm_div, norm_one] at tri
  have left := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) mn
  have right := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) pn
  norm_num [one_div] at left right tri ⊢
  linarith

private theorem sourceU_re_le {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    (sourceU z).re ≤ 5/2 := by
  have first := poleTerm_norm_le_two (a := 3/2) (by norm_num) h0 h1
  have second := poleTerm_norm_le_two (a := 2) (by norm_num) h0 h1
  have firstRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans first)).1
  have secondRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans second)).2
  rw [sourceU_re]
  linarith

/-- A finite real cap is sufficient to control the two circular truncation edges. -/
theorem sourceW_bounded_above {z : ℂ} (h : z ∈ closedModel) : sourceW z ≤ 5 := by
  have left := sourceU_re_le h.2.1 h.2.2.1
  have right := sourceU_re_le (q_re_nonneg h.2.1) h.2.2.2
  rw [sourceW, Complex.add_re]
  linarith

/-- Positive logarithms at the two ends, with no pole in the region. -/
def endBarrier (z : ℂ) : ℝ :=
  Real.log ‖1 + z‖ + Real.log ‖1 + involution z‖

private theorem one_norm_comparisons {z : ℂ} (h : 0 ≤ z.re) :
    1 ≤ ‖1+z‖ ∧ ‖z‖ ≤ ‖1+z‖ := by
  constructor
  · have re := Complex.abs_re_le_norm (1+z)
    have rr : ((1:ℂ)+z).re = 1+z.re := by simp [Complex.add_re]
    rw [rr, abs_of_nonneg (by linarith)] at re
    exact (show (1:ℝ) ≤ 1+z.re by linarith).trans re
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, zero_add]
    nlinarith

private theorem one_add_ne {z : ℂ} (h : 0 ≤ z.re) : 1+z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_norm_comparisons h).1)

theorem endBarrier_harmonicAt {z : ℂ} (h : z ∈ closedModel) : HarmonicAt endBarrier z :=
  ((analyticAt_const.add analyticAt_id).harmonicAt_log_norm (one_add_ne h.2.1)).add
    ((analyticAt_const.add (involution_analyticAt h.1)).harmonicAt_log_norm
      (one_add_ne (q_re_nonneg h.2.1)))

theorem endBarrier_continuousOn_closed : ContinuousOn endBarrier closedModel :=
  fun _z h => (endBarrier_harmonicAt h).1.continuousAt.continuousWithinAt

theorem endBarrier_nonneg {z : ℂ} (h : z ∈ closedModel) : 0 ≤ endBarrier z :=
  add_nonneg (Real.log_nonneg (one_norm_comparisons h.2.1).1)
    (Real.log_nonneg (one_norm_comparisons (q_re_nonneg h.2.1)).1)

theorem endBarrier_ge_log_norm {z : ℂ} (h : z ∈ closedModel) :
    Real.log ‖z‖ ≤ endBarrier z :=
  (Real.log_le_log (norm_pos_iff.mpr h.1) (one_norm_comparisons h.2.1).2).trans
    (le_add_of_nonneg_right (Real.log_nonneg (one_norm_comparisons (q_re_nonneg h.2.1)).1))

theorem endBarrier_ge_log_involution_norm {z : ℂ} (h : z ∈ closedModel) :
    Real.log ‖involution z‖ ≤ endBarrier z := by
  have qnz : involution z ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) h.1)
  exact (Real.log_le_log (norm_pos_iff.mpr qnz) (one_norm_comparisons (q_re_nonneg h.2.1)).2).trans
    (le_add_of_nonneg_left (Real.log_nonneg (one_norm_comparisons h.2.1).1))

end
end KiwiLean.R400.FixedMuDomain
