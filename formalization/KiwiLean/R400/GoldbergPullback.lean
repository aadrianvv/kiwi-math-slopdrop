module

public import KiwiLean.R400.GoldbergStripLift

@[expose] public section

/-!
# Actual annular pullback of f and the log-derivative chain rule

The original z-coordinate sqrt(39) exp(w) maps the open w-strip
into 1 < |z| < 39. A holomorphic f avoiding 0 and 1 there pulls back
to a periodic map with values in the actual covering target.
The based lift through either G template is holomorphic, and
differentiating its factorization is precisely manuscript equation (3).
The marked endpoint itself is not assumed automatically.
-/

namespace KiwiLean.R400.GoldbergPullback

open Set Filter Function UpperHalfPlane
open scoped Topology
open JacobiProduct ThetaLambdaLaw ThetaLambdaCovering LambdaFiniteSymmetries LambdaCompactReduction
open IntervalReplay SampleD StripDeckPeriod StripChart GoldbergStripLift ModularLogDerivative
noncomputable section

def originalWidth : ℝ := Real.log 39 / 2

def zCoordinate (w : ℂ) : ℂ := (Real.sqrt 39 : ℂ) * Complex.exp w

theorem originalWidth_pos : 0 < originalWidth := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem zCoordinate_analyticAt (w : ℂ) : AnalyticAt ℂ zCoordinate w :=
  analyticAt_const.mul analyticAt_id.cexp

theorem zCoordinate_hasDerivAt (w : ℂ) : HasDerivAt zCoordinate (zCoordinate w) w :=
  (Complex.hasDerivAt_exp w).const_mul _

theorem zCoordinate_in_annulus {w : ℂ} (hw : w ∈ wStrip originalWidth) :
    1 < ‖zCoordinate w‖ ∧ ‖zCoordinate w‖ < 39 := by
  have half : Real.exp originalWidth = Real.sqrt 39 := by
    unfold originalWidth
    rw [Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 39)]
  have mag : ‖zCoordinate w‖ = Real.exp (originalWidth + w.re) := by
    unfold zCoordinate
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
      ← half, ← Real.exp_add]
  change |w.re| < originalWidth at hw
  rw [mag]
  have b := abs_lt.mp hw
  constructor
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith [b.1]
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 39), Real.exp_lt_exp]
    unfold originalWidth at *
    linarith [b.2]

theorem zCoordinate_vertical (w : ℂ) : zCoordinate (w + verticalStep) = zCoordinate w := by
  have hp : verticalStep = 2 * (Real.pi : ℂ) * Complex.I := by
    simp [verticalStep, StripFourier.period]
  rw [zCoordinate, Complex.exp_add, hp, Complex.exp_two_pi_mul_I, mul_one]
  rfl

/-- f omits the punctures on the actual open annulus, rather than
everywhere on the disk (where f may take both marked values). -/
def OmitsOnAnnulus (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 39 → f z ≠ 0 ∧ f z ≠ 1

def originalPullback (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39))
    (avoids : OmitsOnAnnulus f) : C(wStrip originalWidth, PuncturedPlane) where
  toFun w := ⟨f (zCoordinate w), avoids _ (zCoordinate_in_annulus w.2).1
    (zCoordinate_in_annulus w.2).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro w
    have disk : zCoordinate (w : ℂ) ∈ Metric.ball 0 39 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (zCoordinate_in_annulus w.2).2
    have inner : ContinuousAt (fun x : wStrip originalWidth => zCoordinate (x : ℂ)) w :=
      (zCoordinate_analyticAt (w : ℂ)).continuousAt.comp continuous_subtype_val.continuousAt
    exact ContinuousAt.comp (f := fun x : wStrip originalWidth => zCoordinate (x : ℂ))
      (g := f) (x := w) (hF (zCoordinate (w : ℂ)) disk).continuousAt inner

theorem originalPullback_vertical (f : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f) :
    (originalPullback f hF avoids : wStrip originalWidth → PuncturedPlane) ∘ shiftW originalWidth =
      originalPullback f hF avoids := by
  funext w
  exact Subtype.ext (congrArg f (zCoordinate_vertical w))

theorem original_exists_lift (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (f : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f) :
    ∃ φ : C(wStrip originalWidth, sourceStrip ell),
      templateMap t ellNonneg ellValue ∘ φ = originalPullback f hF avoids := by
  let w₀ : wStrip originalWidth := ⟨0, wStrip_zero originalWidth_pos⟩
  obtain ⟨v₀, base⟩ := templateMap_surjective t ellNonneg ellValue
    (originalPullback f hF avoids w₀)
  obtain ⟨φ, hφ, _⟩ := existsUnique_templateLift t ellNonneg ellValue originalWidth_pos
    (originalPullback f hF avoids) w₀ v₀ base
  exact ⟨φ, hφ.2⟩

def ambientLift {ell : ℝ} (φ : C(wStrip originalWidth, sourceStrip ell)) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ wStrip originalWidth then φ ⟨w, hw⟩ else 0

theorem ambientLift_inside {ell : ℝ} (φ : C(wStrip originalWidth, sourceStrip ell))
    {w : ℂ} (hw : w ∈ wStrip originalWidth) : ambientLift φ w = (φ ⟨w, hw⟩ : ℂ) := by
  classical
  simp [ambientLift, hw]

theorem ambientLift_continuousOn {ell : ℝ} (φ : C(wStrip originalWidth, sourceStrip ell)) :
    ContinuousOn (ambientLift φ) (wStrip originalWidth) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_subtype_val.comp φ.continuous).congr fun w => (ambientLift_inside φ w.2).symm

theorem original_lift_factorization (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (f : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (φ : C(wStrip originalWidth, sourceStrip ell))
    (lift : templateMap t ellNonneg ellValue ∘ φ = originalPullback f hF avoids) :
    EqOn (f ∘ zCoordinate) (modularG t thetaLambda (exactAlpha t ell) ∘ ambientLift φ)
      (wStrip originalWidth) := by
  intro w hw
  have v := congrArg Subtype.val (congrFun lift ⟨w, hw⟩)
  change (templateMap t ellNonneg ellValue (φ ⟨w, hw⟩) : ℂ) = f (zCoordinate w) at v
  rw [templateMap_coe] at v
  simpa only [Function.comp_def, ambientLift_inside φ hw] using v.symm

theorem ambientLift_analyticAt (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (f : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (φ : C(wStrip originalWidth, sourceStrip ell))
    (lift : templateMap t ellNonneg ellValue ∘ φ = originalPullback f hF avoids)
    {w : ℂ} (hw : w ∈ wStrip originalWidth) : AnalyticAt ℂ (ambientLift φ) w := by
  let g := f ∘ zCoordinate
  let τ := tauCurve (exactAlpha t ell) ∘ ambientLift φ
  let reduced : ℂ → ℂ := if t = 1 then g else targetRotateBackValue ∘ g
  have inV : ∀ u ∈ wStrip originalWidth, ambientLift φ u ∈ sourceStrip ell := by
    intro u hu
    rw [ambientLift_inside φ hu]
    exact (φ ⟨u, hu⟩).2
  have disk : zCoordinate w ∈ Metric.ball 0 39 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (zCoordinate_in_annulus hw).2
  have analyticG : AnalyticAt ℂ g w := (hF _ disk).comp (zCoordinate_analyticAt w)
  have analyticReduced : AnalyticAt ℂ reduced w := by
    by_cases ht : t = 1
    · simpa only [reduced, ht, ↓reduceIte] using analyticG
    · have nz := (avoids _ (zCoordinate_in_annulus hw).1 (zCoordinate_in_annulus hw).2).2
      simp only [reduced, ht, ↓reduceIte, targetRotateBackValue, Function.comp_def]
      exact analyticAt_const.div (analyticAt_const.sub analyticG) (sub_ne_zero.mpr (Ne.symm nz))
  have point : τ w ∈ upper := tauCurve_upper t ellNonneg ellValue (inV w hw)
  have hCont : ContinuousAt τ w :=
    (tauCurve_analyticAt t ellNonneg ellValue (inV w hw)).continuousAt.comp
      ((ambientLift_continuousOn φ).continuousAt ((wStrip_open originalWidth).mem_nhds hw))
  have hEq : thetaLambda ∘ τ =ᶠ[𝓝 w] reduced := by
    filter_upwards [(wStrip_open originalWidth).mem_nhds hw] with u hu
    have fg := original_lift_factorization t ellNonneg ellValue f hF avoids φ lift hu
    change g u = modularG t thetaLambda (exactAlpha t ell) (ambientLift φ u) at fg
    change thetaLambda (τ u) = reduced u
    by_cases ht : t = 1
    · have eq : modularG t thetaLambda (exactAlpha t ell) (ambientLift φ u) = thetaLambda (τ u) := by
        unfold modularG τ
        exact ite_eq_left ht
      have atReduced : reduced u = g u := by unfold reduced; rw [ite_eq_left ht]
      exact eq.symm.trans (fg.symm.trans atReduced.symm)
    · have nz := (thetaLambdaData.avoids _ (tauCurve_upper t ellNonneg ellValue (inV u hu))).1
      change g u = (if t = 1 then _ else _) at fg
      rw [ite_eq_right ht] at fg
      change g u = targetRotateValue (thetaLambda (τ u)) at fg
      simp only [reduced, ht, ↓reduceIte, Function.comp_apply]
      rw [fg]
      exact (targetBack_rotate (z := thetaLambda (τ u)) nz).symm
  have τAnalytic := analyticAt_of_continuous_lambda_lift point hCont analyticReduced hEq
  apply ((inverseChart_analyticAt t ell point).comp τAnalytic).congr
  filter_upwards [(wStrip_open originalWidth).mem_nhds hw] with u hu
  exact inverseChart_tauCurve t ellNonneg ellValue (inV u hu)

def logKernel (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z / (f z * (f z - 1))

/-- The original equation (3), using the actual scale, theta
template and holomorphic lift rather than a formal chain-rule premise. -/
theorem z_mul_logKernel_eq_sourceAmplitude (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (f : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (φ : C(wStrip originalWidth, sourceStrip ell))
    (lift : templateMap t ellNonneg ellValue ∘ φ = originalPullback f hF avoids)
    {w : ℂ} (hw : w ∈ wStrip originalWidth) :
    zCoordinate w * logKernel f (zCoordinate w) =
      sourceA t thetaLambda (exactAlpha t ell) (ambientLift φ w) * deriv (ambientLift φ) w := by
  let G := modularG t thetaLambda (exactAlpha t ell)
  let v := ambientLift φ w
  have vStrip : v ∈ sourceStrip ell := by
    change ambientLift φ w ∈ sourceStrip ell
    rw [ambientLift_inside φ hw]
    exact (φ ⟨w, hw⟩).2
  have inUpper := tauCurve_upper t ellNonneg ellValue vStrip
  have analytics := (thetaLambda_analyticAt inUpper).comp
    (tauCurve_analyticAt t ellNonneg ellValue vStrip)
  have diffG : DifferentiableAt ℂ G v := by
    by_cases ht : t = 1
    · have eq : G = thetaLambda ∘ tauCurve (exactAlpha t ell) := by
        funext x
        unfold G modularG
        exact ite_eq_left ht
      rw [eq]
      exact analytics.differentiableAt
    · have nz := (thetaLambdaData.avoids _ inUpper).1
      have eq : G = fun x => ((thetaLambda ∘ tauCurve (exactAlpha t ell)) x - 1) /
          (thetaLambda ∘ tauCurve (exactAlpha t ell)) x := by
        funext x
        unfold G modularG
        exact ite_eq_right ht
      rw [eq]
      exact (analytics.differentiableAt.sub (differentiableAt_const (1 : ℂ))).div
        analytics.differentiableAt nz
  have disk : zCoordinate w ∈ Metric.ball 0 39 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (zCoordinate_in_annulus hw).2
  have left := (hF _ disk).differentiableAt.hasDerivAt.comp w (zCoordinate_hasDerivAt w)
  have right := diffG.hasDerivAt.comp w
    (ambientLift_analyticAt t ellNonneg ellValue f hF avoids φ lift hw).differentiableAt.hasDerivAt
  have fac := original_lift_factorization t ellNonneg ellValue f hF avoids φ lift
  have nearby : f ∘ zCoordinate =ᶠ[𝓝 w] G ∘ ambientLift φ := by
    filter_upwards [(wStrip_open originalWidth).mem_nhds hw] with u hu
    exact fac hu
  have d := (left.congr_of_eventuallyEq nearby.symm).unique right
  have eval : f (zCoordinate w) = G v := fac hw
  change zCoordinate w * (deriv f (zCoordinate w) / (f (zCoordinate w) * (f (zCoordinate w) - 1))) =
    (deriv G v / (G v * (G v - 1))) * deriv (ambientLift φ) w
  rw [eval]
  calc
    _ = (deriv f (zCoordinate w) * zCoordinate w) / (G v * (G v - 1)) := by ring
    _ = (deriv G v * deriv (ambientLift φ) w) / (G v * (G v - 1)) := by rw [d]
    _ = _ := by ring

end
end KiwiLean.R400.GoldbergPullback
