module

public import KiwiLean.R400.FixedMuComparison
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# From a centered BE arc chart to the fixed-count Dirichlet data

The geometric input is the squared unit-disk chart, with its exact
finite side correspondence. The explicit Möbius map and its argument
construct the harmonic function used in §6, rather than assuming its
value or its comparison with the rational barrier.
-/

namespace KiwiLean.R400.FixedMuArcChart

open Set Filter InnerProductSpace
open scoped ComplexConjugate Topology
open FixedMuArithmetic FixedMuBarrier FixedMuDomain FixedMuComparison
noncomputable section

/-- The square of the BE centered disk coordinate. The two finite
inner edges map to the circle arc with real part above that of p;
the two outside arcs map to its complement. The deleted endpoints
are not covered by this assertion. -/
structure SquaredArcChart (p : ℂ) (v : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ v modelDomain
  disk : ∀ z ∈ modelDomain, ‖v z‖ < 1
  continuous : ContinuousOn v closedModel
  center : v ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 0
  outer : ∀ z ∈ closedModel, z.re = 0 → ‖v z‖ = 1 ∧ (v z).re < p.re
  inner : ∀ z ∈ closedModel, z.re = 1 ∨ (involution z).re = 1 →
    ‖v z‖ = 1 ∧ p.re < (v z).re

/-- Finite arc correspondence, without specifying the zero. -/
structure ArcChart (p : ℂ) (v : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ v modelDomain
  disk : ∀ z ∈ modelDomain, ‖v z‖ < 1
  continuous : ContinuousOn v closedModel
  outer : ∀ z ∈ closedModel, z.re = 0 → ‖v z‖ = 1 ∧ (v z).re < p.re
  inner : ∀ z ∈ closedModel, z.re = 1 ∨ (involution z).re = 1 →
    ‖v z‖ = 1 ∧ p.re < (v z).re

theorem SquaredArcChart.toArcChart {p : ℂ} {v : ℂ → ℂ}
    (c : SquaredArcChart p v) : ArcChart p v :=
  ⟨c.analytic, c.disk, c.continuous, c.outer, c.inner⟩

def arcQuotient (p v : ℂ) : ℂ := conj p * (v - p) / (v - conj p)

theorem arcQuotient_unfold {p v : ℂ} (unit : ‖p‖ = 1) (ne : v ≠ conj p) :
    arcQuotient p v =
      (conj p * ((Complex.normSq v : ℝ) : ℂ) + p - ((2 * v.re : ℝ) : ℂ)) /
        ((Complex.normSq (v - conj p) : ℝ) : ℂ) := by
  have pn : conj p * p = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, unit]
    norm_num
  have numerator :
      (conj p * (v - p)) * conj (v - conj p) =
        conj p * ((Complex.normSq v : ℝ) : ℂ) + p - ((2 * v.re : ℝ) : ℂ) := by
    rw [map_sub, Complex.conj_conj]
    calc
      _ = conj p * (v * conj v) + (conj p * p) * p - (conj p * p) * (v + conj v) := by ring
      _ = _ := by rw [Complex.mul_conj, pn, one_mul, one_mul, Complex.add_conj]
  have denom : v - conj p ≠ 0 := sub_ne_zero.mpr ne
  have nsNZ : ((Complex.normSq (v - conj p) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr denom).ne'
  apply (div_eq_div_iff denom nsNZ).2
  calc
    (conj p * (v - p)) * ((Complex.normSq (v - conj p) : ℝ) : ℂ) =
        ((conj p * (v - p)) * conj (v - conj p)) * (v - conj p) := by
          rw [← Complex.mul_conj (v - conj p)]
          ring
    _ = _ := by rw [numerator]

private theorem disk_ne_conj {p v : ℂ} (unit : ‖p‖ = 1) (disk : ‖v‖ < 1) :
    v ≠ conj p := by
  intro eq
  rw [eq, Complex.norm_conj, unit] at disk
  exact (lt_irrefl _ disk)

theorem arcQuotient_upper {p v : ℂ} (unit : ‖p‖ = 1) (pUpper : 0 < p.im)
    (disk : ‖v‖ < 1) : 0 < (arcQuotient p v).im := by
  have ne := disk_ne_conj unit disk
  have denom := Complex.normSq_pos.mpr (sub_ne_zero.mpr ne)
  have sq : Complex.normSq v < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [mul_pos (sub_pos.mpr disk) (show 0 < 1 + ‖v‖ by positivity)]
  rw [arcQuotient_unfold unit ne, Complex.div_ofReal_im]
  apply div_pos _ denom
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.conj_im, mul_zero, zero_add, sub_zero]
  nlinarith [mul_pos pUpper (sub_pos.mpr sq)]

theorem arcQuotient_circle {p v : ℂ} (unit : ‖p‖ = 1) (circle : ‖v‖ = 1)
    (ne : v.re ≠ p.re) :
    (arcQuotient p v).im = 0 ∧
      (arcQuotient p v).re = 2 * (p.re - v.re) / Complex.normSq (v - conj p) := by
  have nz : v ≠ conj p := by
    intro e
    exact ne (by rw [e, Complex.conj_re])
  rw [arcQuotient_unfold unit nz, ← Complex.sq_norm v, circle, Complex.div_ofReal_im,
    Complex.div_ofReal_re]
  norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem arcQuotient_zero {p : ℂ} (unit : ‖p‖ = 1) : arcQuotient p 0 = p := by
  have nz : conj p ≠ 0 := norm_pos_iff.mp (by rw [Complex.norm_conj, unit]; norm_num)
  rw [arcQuotient, zero_sub, zero_sub, mul_neg, neg_div_neg_eq, div_eq_iff nz]
  ring

private theorem chart_ne_conj {p : ℂ} {v : ℂ → ℂ} (unit : ‖p‖ = 1)
    (chart : ArcChart p v) {z : ℂ} (h : z ∈ closedModel) : v z ≠ conj p := by
  by_cases inside : z ∈ modelDomain
  · exact disk_ne_conj unit (chart.disk z inside)
  · have boundary : z.re = 0 ∨ z.re = 1 ∨ (involution z).re = 1 := by
      by_contra! ne
      exact inside ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm ne.1),
        lt_of_le_of_ne h.2.2.1 ne.2.1, lt_of_le_of_ne h.2.2.2 ne.2.2⟩
    intro e
    have re : (v z).re = p.re := by rw [e, Complex.conj_re]
    rcases boundary with outer | inner
    · exact (chart.outer z h outer).2.ne re
    · exact (chart.inner z h inner).2.ne re.symm

private theorem chart_arcQuotient_ne_zero {p : ℂ} {v : ℂ → ℂ}
    (unit : ‖p‖ = 1) (chart : ArcChart p v) {z : ℂ} (h : z ∈ closedModel) :
    arcQuotient p (v z) ≠ 0 := by
  have pNZ : conj p ≠ 0 := norm_pos_iff.mp (by rw [Complex.norm_conj, unit]; norm_num)
  have pv : v z ≠ p := by
    by_cases inside : z ∈ modelDomain
    · have disk := chart.disk z inside
      intro e
      rw [e, unit] at disk
      exact (lt_irrefl _ disk)
    · have boundary : z.re = 0 ∨ z.re = 1 ∨ (involution z).re = 1 := by
        by_contra! ne
        exact inside ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm ne.1),
          lt_of_le_of_ne h.2.2.1 ne.2.1, lt_of_le_of_ne h.2.2.2 ne.2.2⟩
      intro e
      have re := congrArg Complex.re e
      rcases boundary with outer | inner
      · exact (chart.outer z h outer).2.ne re
      · exact (chart.inner z h inner).2.ne re.symm
  exact div_ne_zero (mul_ne_zero pNZ (sub_ne_zero.mpr pv))
    (sub_ne_zero.mpr (chart_ne_conj unit chart h))

/-- The normalized upper angle is written with arccos so that it
is continuous up to the negative real axis from the upper half-plane. -/
def normalizedAngle (w : ℂ) : ℝ := Real.pi⁻¹ * Real.arccos (w.re / ‖w‖)

def chartDirichlet (p : ℂ) (v : ℂ → ℂ) (z : ℂ) : ℝ :=
  normalizedAngle (arcQuotient p (v z))

private theorem angle_eq_log_im {w : ℂ} (h : 0 < w.im) :
    normalizedAngle w = Real.pi⁻¹ * (Complex.log w).im := by
  have hz : w ≠ 0 := by intro eq; simp [eq] at h
  rw [normalizedAngle, ← Complex.cos_arg hz, Real.arccos_cos
    (Complex.arg_nonneg_iff.2 h.le) (Complex.arg_le_pi _), Complex.log_im]

private theorem angle_real_pos {w : ℂ} (im : w.im = 0) (pos : 0 < w.re) :
    normalizedAngle w = 0 := by
  have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using im)
  have n : ‖w‖ = w.re := by
    conv_lhs => rw [e]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  rw [normalizedAngle, n, div_self pos.ne', Real.arccos_one, mul_zero]

private theorem angle_real_neg {w : ℂ} (im : w.im = 0) (neg : w.re < 0) :
    normalizedAngle w = 1 := by
  have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using im)
  have n : ‖w‖ = -w.re := by
    conv_lhs => rw [e]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg neg]
  have ratio : w.re / -w.re = -1 := by field_simp [neg.ne]
  rw [normalizedAngle, n, ratio, Real.arccos_neg_one, inv_mul_cancel₀ Real.pi_ne_zero]

theorem chartDirichlet_data_unpointed {p : ℂ} {v : ℂ → ℂ} (unit : ‖p‖ = 1)
    (pUpper : 0 < p.im) (chart : ArcChart p v) :
    InnerDirichletData (chartDirichlet p v) := by
  constructor
  · intro z hz
    have analyticQ : AnalyticAt ℂ (fun w => arcQuotient p (v w)) z := by
      apply (analyticAt_const.mul ((chart.analytic z hz).sub analyticAt_const)).div
        ((chart.analytic z hz).sub analyticAt_const)
      exact sub_ne_zero.mpr (chart_ne_conj unit chart (model_subset_closed hz))
    have upper (w : ℂ) (hw : w ∈ modelDomain) : 0 < (arcQuotient p (v w)).im :=
      arcQuotient_upper unit pUpper (chart.disk w hw)
    have logA := analyticQ.clog (Complex.mem_slitPlane_iff.2 (Or.inr (upper z hz).ne'))
    have harmonic : HarmonicAt
        (fun w => Real.pi⁻¹ * (Complex.log (arcQuotient p (v w))).im) z :=
      logA.harmonicAt_im.const_smul
    apply (harmonicAt_congr_nhds (f₂ := fun w =>
      Real.pi⁻¹ * (Complex.log (arcQuotient p (v w))).im) ?_).2 harmonic
    filter_upwards [model_open.mem_nhds hz] with w hw
    exact angle_eq_log_im (upper w hw)
  · have num : ContinuousOn (fun z => conj p * (v z - p)) closedModel :=
      continuousOn_const.mul (chart.continuous.sub continuousOn_const)
    have den : ContinuousOn (fun z => v z - conj p) closedModel :=
      chart.continuous.sub continuousOn_const
    have qcont : ContinuousOn (fun z => arcQuotient p (v z)) closedModel :=
      num.div den (fun _ hz => sub_ne_zero.mpr (chart_ne_conj unit chart hz))
    have ratio : ContinuousOn (fun z => (arcQuotient p (v z)).re / ‖arcQuotient p (v z)‖)
        closedModel :=
      (Complex.continuous_re.comp_continuousOn qcont).div qcont.norm
        (fun _ h => (norm_pos_iff.mpr (chart_arcQuotient_ne_zero unit chart h)).ne')
    exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn ratio)
  · intro z _
    exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.arccos_nonneg _)
  · intro z hz edge
    obtain ⟨circle, side⟩ := chart.outer z hz edge
    obtain ⟨im, re⟩ := arcQuotient_circle unit circle side.ne
    apply angle_real_pos im
    rw [re]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr side))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr (chart_ne_conj unit chart hz)))
  · intro z hz edge
    obtain ⟨circle, side⟩ := chart.inner z hz edge
    obtain ⟨im, re⟩ := arcQuotient_circle unit circle side.ne.symm
    apply angle_real_neg im
    rw [re]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr side))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr (chart_ne_conj unit chart hz)))

theorem chartDirichlet_data {p : ℂ} {v : ℂ → ℂ} (unit : ‖p‖ = 1)
    (pUpper : 0 < p.im) (chart : SquaredArcChart p v) :
    InnerDirichletData (chartDirichlet p v) :=
  chartDirichlet_data_unpointed unit pUpper chart.toArcChart

theorem chartDirichlet_center {p : ℂ} {v : ℂ → ℂ} (unit : ‖p‖ = 1)
    (chart : SquaredArcChart p v) :
    chartDirichlet p v ((Real.sqrt 2 / 2 : ℝ) : ℂ) =
      2 * (Real.arccos p.re / (2 * Real.pi)) := by
  rw [chartDirichlet, chart.center, arcQuotient_zero unit, normalizedAngle, unit, div_one]
  field_simp [Real.pi_ne_zero]

/-- The computed real lower bound now needs only a centered conformal
arc chart with its correct side correspondence, not a harmonic-measure
input or value. -/
theorem center_comparison_of_chart {p : ℂ} {v : ℂ → ℂ} (unit : ‖p‖ = 1)
    (pUpper : 0 < p.im) (chart : SquaredArcChart p v) :
    centerValue ≤ 2 * (Real.arccos p.re / (2 * Real.pi)) :=
  center_comparison (chartDirichlet_data unit pUpper chart) (chartDirichlet_center unit chart)

end
end KiwiLean.R400.FixedMuArcChart
