import KiwiLean.R400.TraceAnnulusFromLift
import KiwiLean.R400.GoldbergStripLift
import KiwiLean.R400.LambdaMarkedTransport
import KiwiLean.R400.FreeLoopMarking

/-!
# R400 §1: produce the actual holomorphic lift from the annular marking

Lift the analytic map through the actual theta-lambda covering. A free
homotopy of its middle circle to the specified marked word supplies the
connector, so the checked marked endpoint gives the global deck action.
The analytic local inverse then gives an ambient holomorphic lift on the
source strip. No lift or monodromy away from the basepoint is assumed.
-/

set_option autoImplicit false

namespace KiwiLean.R400.BEAnnulus

open Set Filter Function unitInterval UpperHalfPlane
open scoped Topology MatrixGroups
open JacobiProduct ThetaLambdaLaw ThetaLambdaCovering
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy LambdaMarkedTransport
open GoldbergStripLift StripDeckPeriod
noncomputable section

/-- The actual positive vertical turn through a point of the logarithmic strip. -/
def verticalTurnPath {a : ℝ} (w : wStrip a) : Path w (shiftW a w) where
  toFun u := ⟨(w : ℂ) + verticalStep * ((u : ℝ) : ℂ), by
    have hw : |(w : ℂ).re| < a := w.2
    change |((w : ℂ) + verticalStep * ((u : ℝ) : ℂ)).re| < a
    simpa [verticalStep, Complex.add_re, Complex.mul_re, Complex.mul_im] using hw⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp [shiftW]

/-- The actual image of the vertical turn, closed by periodicity. -/
def stripImageLoop {a : ℝ} (F : C(wStrip a, PuncturedPlane))
    (turn : (F : wStrip a → PuncturedPlane) ∘ shiftW a = F) (w : wStrip a) :
    Path (F w) (F w) :=
  ((verticalTurnPath w).map F.continuous).cast rfl (congrFun turn w).symm

theorem exists_upper_lift_of_based_strip_marking {a : ℝ} (F : C(wStrip a, PuncturedPlane))
    (turn : (F : wStrip a → PuncturedPlane) ∘ shiftW a = F) (w : wStrip a)
    (word : Word) (y : ℝ) (hy : 1 ≤ y) (β : Path baseTarget (F w))
    (marking : ((β.trans (stripImageLoop F turn w)).trans β.symm).Homotopic (wordLoop y hy word)) :
    ∃ lift : C(wStrip a, ℍ), lambdaMap ∘ lift = F ∧
      (lift : wStrip a → ℍ) ∘ shiftW a = (fun τ => wordSL word • τ) ∘ lift := by
  let _ : ContractibleSpace (wStrip a) := (wStrip_convex a).contractibleSpace ⟨w, w.2⟩
  let _ : LocallyPathConnectedSpace (wStrip a) :=
    (wStrip_open a).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let τ₀ : ℍ := basedConnector β
  let γ := stripImageLoop F turn w
  obtain ⟨lift, ⟨liftAtBase, factor⟩, _⟩ := existsUnique_lambda_lift F w τ₀ (basedConnector β).2
  let Γ : C(I, ℍ) := ⟨fun u => lift (verticalTurnPath w u),
    lift.continuous.comp (verticalTurnPath w).continuous⟩
  have projects : lambdaMap ∘ Γ = γ := by
    funext u
    exact congrFun factor (verticalTurnPath w u)
  have starts : Γ 0 = τ₀ := by
    change lift (verticalTurnPath w 0) = τ₀
    rw [(verticalTurnPath w).source, liftAtBase]
  have matched : Γ = lambdaMap_isCoveringMap.liftPath γ τ₀
      (γ.source.trans (basedConnector β).2.symm) :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr ⟨projects, starts⟩
  have endpoint : lift (shiftW a w) = wordSL word • lift w := by
    have oneEnd : Γ 1 = wordSL word • τ₀ :=
      (congrFun (congrArg DFunLike.coe matched) 1).trans
        (transported_marked_endpoint β γ y hy word marking)
    change lift (verticalTurnPath w 1) = _ at oneEnd
    rw [(verticalTurnPath w).target] at oneEnd
    exact oneEnd.trans (congrArg (fun τ : ℍ => wordSL word • τ) liftAtBase.symm)
  have fixed : lambdaMap ∘ (fun τ : ℍ => wordSL word • τ) = lambdaMap :=
    funext (lambda_wordSL word)
  exact ⟨lift, factor, lift_equivariance_of_endpoint lift.continuous (shiftW_continuous a)
    (wordSL_smul_continuous word) factor turn fixed w endpoint⟩

/-- A centered unit outer-radius annulus. -/
def unitAnnulus (ρ : ℝ) : Set ℂ := {z | ρ < ‖z‖ ∧ ‖z‖ < 1}

/-- Exponentiate the logarithmic strip about the actual middle circle. -/
def annularCoordinate (ρ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w + ((Real.log ρ / 2 : ℝ) : ℂ))

private theorem annularCoordinate_analyticAt (ρ : ℝ) (w : ℂ) :
    AnalyticAt ℂ (annularCoordinate ρ) w :=
  (analyticAt_id.add analyticAt_const).cexp

theorem annularCoordinate_in_annulus {ρ : ℝ} (radiusPos : 0 < ρ)
    {w : ℂ} (inside : w ∈ wStrip (sourceHalfWidthOfRadius ρ)) :
    annularCoordinate ρ w ∈ unitAnnulus ρ := by
  have strip : |w.re| < -Real.log ρ / 2 := inside
  obtain ⟨left, right⟩ := abs_lt.mp strip
  change ρ < ‖annularCoordinate ρ w‖ ∧ ‖annularCoordinate ρ w‖ < 1
  simp only [annularCoordinate, Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
  constructor
  · calc
      ρ = Real.exp (Real.log ρ) := (Real.exp_log radiusPos).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith

theorem annularCoordinate_turn (ρ : ℝ) (w : ℂ) :
    annularCoordinate ρ (w + verticalStep) = annularCoordinate ρ w := by
  have step : verticalStep = 2 * (Real.pi : ℂ) * Complex.I := by
    simp [verticalStep, StripFourier.period]
  unfold annularCoordinate
  rw [add_right_comm w, Complex.exp_add, step, Complex.exp_two_pi_mul_I, mul_one]

/-- Actual puncture-omitting map on the logarithmic source strip. -/
def annulusPullback {ρ : ℝ} (radiusPos : 0 < ρ) (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (unitAnnulus ρ))
    (omits : ∀ z ∈ unitAnnulus ρ, f z ≠ 0 ∧ f z ≠ 1) :
    C(wStrip (sourceHalfWidthOfRadius ρ), PuncturedPlane) where
  toFun w := ⟨f (annularCoordinate ρ w), omits _ (annularCoordinate_in_annulus radiusPos w.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro w
    have inner : ContinuousAt
        (fun u : wStrip (sourceHalfWidthOfRadius ρ) => annularCoordinate ρ (u : ℂ)) w :=
      (annularCoordinate_analyticAt ρ w).continuousAt.comp continuous_subtype_val.continuousAt
    exact ContinuousAt.comp (f := fun u : wStrip (sourceHalfWidthOfRadius ρ) => annularCoordinate ρ (u : ℂ))
      (g := f) (x := w) (analytic _ (annularCoordinate_in_annulus radiusPos w.2)).continuousAt inner

theorem annulusPullback_turn {ρ : ℝ} (radiusPos : 0 < ρ) (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (unitAnnulus ρ))
    (omits : ∀ z ∈ unitAnnulus ρ, f z ≠ 0 ∧ f z ≠ 1) :
    (annulusPullback radiusPos f analytic omits : wStrip (sourceHalfWidthOfRadius ρ) → PuncturedPlane)
      ∘ shiftW (sourceHalfWidthOfRadius ρ) = annulusPullback radiusPos f analytic omits := by
  funext w
  exact Subtype.ext (congrArg f (annularCoordinate_turn ρ w))

/-- The starting point projects to the positive real point on the middle circle. -/
def annulusBase {ρ : ℝ} (radiusPos : 0 < ρ) (radiusLT : ρ < 1) :
    wStrip (sourceHalfWidthOfRadius ρ) :=
  ⟨0, wStrip_zero (div_pos (neg_pos.mpr (Real.log_neg radiusPos radiusLT)) (by norm_num))⟩

private def ambientUpperLift {a : ℝ} (lift : C(wStrip a, ℍ)) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ wStrip a then ↑(lift ⟨w, hw⟩) else 0

private theorem ambientUpperLift_eq {a : ℝ} (lift : C(wStrip a, ℍ))
    {w : ℂ} (hw : w ∈ wStrip a) : ambientUpperLift lift w = (lift ⟨w, hw⟩ : ℂ) := by
  classical
  simp [ambientUpperLift, hw]

private theorem ambientUpperLift_continuousOn {a : ℝ} (lift : C(wStrip a, ℍ)) :
    ContinuousOn (ambientUpperLift lift) (wStrip a) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (UpperHalfPlane.continuous_coe.comp lift.continuous).congr fun w => (ambientUpperLift_eq lift w.2).symm

/-- BE (2.4) for a puncture-omitting holomorphic annular map whose
middle-circle image is freely marked by a hyperbolic word.
The upper-plane lift, its analyticity, its global monodromy and the
annular metric comparison are all proved from the actual marking. -/
theorem traceBEAnnularRadius_le_of_annulus_free_marking {ρ : ℝ}
    (radiusPos : 0 < ρ) (radiusLT : ρ < 1) (word : Word)
    (hyperbolic : 2 < (wordMatrix word).trace.natAbs) (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (unitAnnulus ρ))
    (omits : ∀ z ∈ unitAnnulus ρ, f z ≠ 0 ∧ f z ≠ 1)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0, u) = wordLoop y hy word u)
    (finish : ∀ u, H (1, u) =
      stripImageLoop (annulusPullback radiusPos f analytic omits)
        (annulusPullback_turn radiusPos f analytic omits) (annulusBase radiusPos radiusLT) u)
    (closed : ∀ s, H (s, 0) = H (s, 1)) :
    traceBEAnnularRadius (wordMatrix word).trace.natAbs ≤ ρ := by
  let a := sourceHalfWidthOfRadius ρ
  let F := annulusPullback radiusPos f analytic omits
  let w₀ := annulusBase radiusPos radiusLT
  have turnF := annulusPullback_turn radiusPos f analytic omits
  obtain ⟨β, marking⟩ := FreeLoopMarking.exists_connector_of_free_loop_homotopy
    (wordLoop y hy word) (stripImageLoop F turnF w₀) H start finish closed
  obtain ⟨lift, factor, deck⟩ :=
    exists_upper_lift_of_based_strip_marking F turnF w₀ word y hy β marking
  let tau := ambientUpperLift lift
  have upper (w : ℂ) (hw : w ∈ logStrip a) : 0 < (tau w).im := by
    rw [show tau w = (lift ⟨w, hw⟩ : ℂ) from ambientUpperLift_eq lift hw]
    exact (lift ⟨w, hw⟩).im_pos
  have analyticTau : AnalyticOnNhd ℂ tau (logStrip a) := by
    intro w hw
    apply analyticAt_of_continuous_lambda_lift (f := f ∘ annularCoordinate ρ) (upper w hw)
    · exact (ambientUpperLift_continuousOn lift).continuousAt ((wStrip_open a).mem_nhds hw)
    · exact (analytic _ (annularCoordinate_in_annulus radiusPos hw)).comp (annularCoordinate_analyticAt ρ w)
    · filter_upwards [(wStrip_open a).mem_nhds hw] with u hu
      change thetaLambda (tau u) = f (annularCoordinate ρ u)
      rw [show tau u = (lift ⟨u, hu⟩ : ℂ) from ambientUpperLift_eq lift hu]
      exact congrArg Subtype.val (congrFun factor ⟨u, hu⟩)
  apply traceBEAnnularRadius_le_of_marked_upper_lift radiusPos radiusLT word hyperbolic tau analyticTau upper
  intro w hw
  have hw' := wStrip_vertical (a := a) hw
  have τsub : (⟨tau w, upper w hw⟩ : ℍ) = lift ⟨w, hw⟩ :=
    UpperHalfPlane.ext (ambientUpperLift_eq lift hw)
  change tau (w + verticalStep) = ((wordSL word • (⟨tau w, upper w hw⟩ : ℍ) : ℍ) : ℂ)
  rw [τsub, show tau (w + verticalStep) = (lift ⟨w + verticalStep, hw'⟩ : ℂ) from
    ambientUpperLift_eq lift hw']
  exact congrArg ((↑) : ℍ → ℂ) (congrFun deck ⟨w, hw⟩)

end

end KiwiLean.R400.BEAnnulus
