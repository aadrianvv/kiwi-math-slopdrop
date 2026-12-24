module

public import KiwiLean.R400.StripDeckPeriod
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

@[expose] public section

/-!
# The exact biholomorphic Goldberg strip chart

The inverse Möbius coordinate has real part
2 sqrt(6) Im(z) / |z - (3 + sqrt(6))|². It is therefore in the
right half-plane, where the principal logarithm is holomorphic and
inverts the strip exponential with no period ambiguity.
-/

namespace KiwiLean.R400.StripChart

open UpperHalfPlane JacobiProduct IntervalReplay SampleD StripDeckPeriod
open Set Filter
open scoped Topology
noncomputable section

/-- The inverse Möbius coordinate before taking the logarithm. -/
def chartNome (z : ℂ) : ℂ := Complex.I * (z - fixedMinus) / (z - fixedPlus)

def inverseChart (t : ℕ) (ell : ℝ) (z : ℂ) : ℂ :=
  Complex.log (chartNome z) / exactAlpha t ell

private theorem fixedPlus_ne {z : ℂ} (hz : z ∈ upper) : z - fixedPlus ≠ 0 := by
  have hp : 0 < z.im := hz
  intro eq
  rw [sub_eq_zero.mp eq] at hp
  simp [fixedPlus] at hp

theorem chartNome_re (z : ℂ) :
    (chartNome z).re = 2 * Real.sqrt 6 * z.im / Complex.normSq (z - fixedPlus) := by
  unfold chartNome
  rw [Complex.div_re, ← add_div]
  congr 1
  simp [fixedMinus, fixedPlus, Complex.mul_re, Complex.mul_im]
  ring

theorem chartNome_re_pos {z : ℂ} (hz : z ∈ upper) : 0 < (chartNome z).re := by
  rw [chartNome_re]
  have h : 0 < z.im := hz
  exact div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) h)
    (Complex.normSq_pos.mpr (fixedPlus_ne hz))

private theorem chartNome_nonzero {z : ℂ} (hz : z ∈ upper) : chartNome z ≠ 0 := by
  intro h
  have hp := chartNome_re_pos hz
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

private theorem chartNome_ratio (z : ℂ) : chartNome z = Complex.I / fixedRatio z := by
  unfold chartNome fixedRatio
  rw [div_div_eq_mul_div]

private theorem alpha_ne {t : ℕ} {ell : ℝ} (h : 0 < ell) : exactAlpha t ell ≠ 0 := by
  unfold exactAlpha
  apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
  apply Complex.ofReal_ne_zero.mpr
  have hs : ((caseSign t : ℤ) : ℝ) ≠ 0 := by by_cases ht : t = 1 <;> simp [caseSign, ht]
  exact div_ne_zero (mul_ne_zero hs h.ne') Real.pi_ne_zero

private theorem strip_iff_phase (t : ℕ) {ell : ℝ} (h : 0 < ell) (v : ℂ) :
    v ∈ sourceStrip ell ↔ |(exactAlpha t ell * v).im| < Real.pi / 2 := by
  have unit : |((caseSign t : ℤ) : ℝ)| = 1 := by by_cases first : t = 1 <;> simp [caseSign, first]
  have scalar : |((caseSign t : ℤ) : ℝ) * ell / Real.pi| = ell / Real.pi := by
    rw [abs_div, abs_mul, unit, one_mul, abs_of_nonneg h.le, abs_of_nonneg Real.pi_pos.le]
  have absPhase : |(exactAlpha t ell * v).im| = ell / Real.pi * |v.re| := by
    simp [exactAlpha, Complex.mul_re, Complex.mul_im, abs_mul, scalar]
  have half : (ell / Real.pi) * sourceWidth ell = Real.pi / 2 := by
    unfold sourceWidth
    field_simp [h.ne', Real.pi_ne_zero]
  change |v.re| < sourceWidth ell ↔ _
  rw [absPhase, ← half]
  exact (mul_lt_mul_iff_right₀ (div_pos h Real.pi_pos)).symm

theorem inverseChart_mem_sourceStrip (t : ℕ) {ell : ℝ} (ellPos : 0 < ell) {z : ℂ}
    (hz : z ∈ upper) : inverseChart t ell z ∈ sourceStrip ell := by
  apply (strip_iff_phase t ellPos _).mpr
  rw [inverseChart, ← mul_div_assoc, mul_div_cancel_left₀ _ (alpha_ne ellPos), Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (chartNome_re_pos hz))

theorem tauCurve_inverseChart (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) {z : ℂ} (hz : z ∈ upper) :
    tauCurve (exactAlpha t ell) (inverseChart t ell z) = z := by
  have ellPos := ell_pos nonneg value
  have active := inverseChart_mem_sourceStrip t ellPos hz
  have upperChart := tauCurve_upper t nonneg value active
  have denom := tau_denominator_ne upperChart
  apply fixedRatio_injective_on_upper upperChart hz
  rw [tauCurve, fixedRatio_chart denom, inverseChart,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (alpha_ne ellPos), Complex.exp_log (chartNome_nonzero hz), chartNome_ratio]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Complex.I_ne_zero]

theorem inverseChart_tauCurve (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) {v : ℂ} (inside : v ∈ sourceStrip ell) :
    inverseChart t ell (tauCurve (exactAlpha t ell) v) = v := by
  have ellPos := ell_pos nonneg value
  have upperChart := tauCurve_upper t nonneg value inside
  have denom := tau_denominator_ne upperChart
  have bounds := abs_lt.mp ((strip_iff_phase t ellPos v).mp inside)
  have lo : -Real.pi < (exactAlpha t ell * v).im := by linarith [bounds.1, Real.pi_pos]
  have hi : (exactAlpha t ell * v).im ≤ Real.pi := by linarith [bounds.2, Real.pi_pos]
  unfold inverseChart
  rw [chartNome_ratio, tauCurve, fixedRatio_chart denom, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Complex.I_ne_zero, Complex.log_exp lo hi,
    mul_div_cancel_left₀ _ (alpha_ne ellPos)]

theorem inverseChart_analyticAt (t : ℕ) (ell : ℝ) {z : ℂ} (hz : z ∈ upper) :
    AnalyticAt ℂ (inverseChart t ell) z := by
  have nome : AnalyticAt ℂ chartNome z := by
    unfold chartNome
    exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_id.sub analyticAt_const) (fixedPlus_ne hz)
  have cut : chartNome z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (chartNome_re_pos hz))
  by_cases ha : exactAlpha t ell = 0
  · have zero : inverseChart t ell = (fun _ : ℂ => 0) := by
      funext w
      unfold inverseChart
      rw [ha, div_zero]
    rw [zero]
    exact analyticAt_const
  · unfold inverseChart
    exact (nome.clog cut).div analyticAt_const ha

theorem tauCurve_analyticAt (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) {v : ℂ} (hv : v ∈ sourceStrip ell) :
    AnalyticAt ℂ (tauCurve (exactAlpha t ell)) v := by
  have denom := tau_denominator_ne (tauCurve_upper t nonneg value hv)
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp (exactAlpha t ell * w)) v :=
    (analyticAt_const.mul analyticAt_id).cexp
  unfold tauCurve exactTau
  exact analyticAt_const.add ((analyticAt_const.mul (he.add analyticAt_const)).div
    (he.sub analyticAt_const) denom)

/-- The forward chart and its explicitly holomorphic inverse are
mutual inverses on the actual two domains. -/
def stripHomeomorphUpper (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) : sourceStrip ell ≃ₜ ℍ where
  toFun v := ⟨tauCurve (exactAlpha t ell) v, tauCurve_upper t nonneg value v.2⟩
  invFun τ := ⟨inverseChart t ell τ, inverseChart_mem_sourceStrip t (ell_pos nonneg value) τ.im_pos⟩
  left_inv v := Subtype.ext (inverseChart_tauCurve t nonneg value v.2)
  right_inv τ := UpperHalfPlane.ext (tauCurve_inverseChart t nonneg value τ.im_pos)
  continuous_toFun := by
    apply Continuous.upperHalfPlaneMk
    exact continuousOn_iff_continuous_domRestrict.mp (fun _ hv =>
      (tauCurve_analyticAt t nonneg value hv).continuousAt.continuousWithinAt)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro τ
    exact (inverseChart_analyticAt t ell τ.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt

end
end KiwiLean.R400.StripChart
