import KiwiLean.R400.GoldbergPullback
import KiwiLean.R400.LambdaMarkedTransport
import KiwiLean.R400.TraceTenChartConjugation
import KiwiLean.R400.FreeLoopMarking

/-!
# Original Goldberg equation (2) from the marked trace-ten word

The actual loop is the image of the upward vertical period in the
original w-strip. The only remaining topological input is its
specified based marking, precisely including the connector needed
when f(sqrt(39)) is not 1/2. The checked word endpoint and signed
chart conjugation give the positive shift at one basepoint. Uniqueness
of lifts then gives the entire positive shift, while the proved
GoldbergPullback results give holomorphic factorization and equation (3).
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergMarkedFactorization

open Set Function unitInterval UpperHalfPlane
open scoped Topology MatrixGroups
open LambdaFiniteSymmetries LambdaCompactReduction ThetaLambdaCovering
open LambdaMarkedLoops LambdaWordMonodromy LambdaMarkedTransport
open StripChart StripDeckPeriod GoldbergStripLift GoldbergPullback TraceTenChartConjugation
noncomputable section

def originalBase : wStrip originalWidth := ⟨0, wStrip_zero originalWidth_pos⟩

theorem original_vertical_in (w : wStrip originalWidth) (u : I) :
    (w : ℂ) + verticalStep * ((u : ℝ) : ℂ) ∈ wStrip originalWidth := by
  change |((w : ℂ) + verticalStep * ((u : ℝ) : ℂ)).re| < originalWidth
  have hw : |(w : ℂ).re| < originalWidth := w.2
  simpa [verticalStep, Complex.add_re, Complex.mul_re, Complex.mul_im] using hw

def originalVertical (w : wStrip originalWidth) : Path w (shiftW originalWidth w) where
  toFun u := ⟨(w : ℂ) + verticalStep * ((u : ℝ) : ℂ), original_vertical_in w u⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp [shiftW]

theorem originalVertical_zCoordinate (w : wStrip originalWidth) (u : I) :
    zCoordinate (originalVertical w u) = zCoordinate w * positiveTurn u := by
  have hp : verticalStep = 2 * (Real.pi : ℂ) * Complex.I := by
    simp [verticalStep, StripFourier.period]
  change zCoordinate ((w : ℂ) + verticalStep * ((u : ℝ) : ℂ)) = _
  unfold zCoordinate positiveTurn
  rw [Complex.exp_add, hp]
  exact (mul_assoc _ _ _).symm

def originalImageLoop (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39))
    (avoids : OmitsOnAnnulus f) :
    Path (originalPullback f hF avoids originalBase) (originalPullback f hF avoids originalBase) :=
  ((originalVertical originalBase).map (originalPullback f hF avoids).continuous).cast rfl
    (congrFun (originalPullback_vertical f hF avoids) originalBase).symm

/-- Exact marked trace-ten factorization in the original coordinates.
Only the BE loop's marked word is supplied, not an assumed strip lift,
monodromy action, holomorphic continuation, or full equivariance. -/
theorem original_periodic_factorization_of_marking
    (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (y : ℝ) (hy : 1 ≤ y) (β : Path baseTarget (originalPullback f hF avoids originalBase))
    (marking : ((β.trans (originalImageLoop f hF avoids)).trans β.symm).Homotopic
      (wordLoop y hy (chosenTraceTenWord t))) :
    ∃ φ : C(wStrip originalWidth, sourceStrip ell),
      templateMap t h hc ∘ φ = originalPullback f hF avoids ∧
      (φ : wStrip originalWidth → sourceStrip ell) ∘ shiftW originalWidth = shiftV ell ∘ φ := by
  let γ := originalImageLoop f hF avoids
  let τ₀ : ℍ := basedConnector β
  let c := chartChange t
  let chart := stripHomeomorphUpper t h hc
  let v₀ := chart.symm (c⁻¹ • τ₀)
  have normalizedBase : c • chart v₀ = τ₀ := by
    change c • chart (chart.symm (c⁻¹ • τ₀)) = τ₀
    rw [chart.apply_symm_apply, smul_inv_smul]
  have base : templateMap t h hc v₀ = originalPullback f hF avoids originalBase := by
    rw [charted_templateMap, show stripHomeomorphUpper t h hc = chart from rfl,
      show chartChange t = c from rfl, normalizedBase]
    exact (basedConnector β).2
  obtain ⟨φ, ⟨φBase, factor⟩, _⟩ := existsUnique_templateLift t h hc originalWidth_pos
    (originalPullback f hF avoids) originalBase v₀ base
  have c_cont : Continuous (fun τ : ℍ => c • τ) := by
    change Continuous (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ c) • τ)
    exact continuous_const_smul _
  let Γ : C(I, ℍ) := ⟨fun u => c • chart (φ (originalVertical originalBase u)),
    c_cont.comp (chart.continuous.comp (φ.continuous.comp (originalVertical originalBase).continuous))⟩
  have above : lambdaMap ∘ Γ = γ := by
    funext u
    change lambdaMap (c • chart (φ (originalVertical originalBase u))) =
      originalPullback f hF avoids (originalVertical originalBase u)
    rw [← charted_templateMap t h hc]
    exact congrFun factor _
  have starts : Γ 0 = τ₀ := by
    change c • chart (φ (originalVertical originalBase 0)) = τ₀
    rw [(originalVertical originalBase).source, φBase, normalizedBase]
  have matched : Γ = lambdaMap_isCoveringMap.liftPath γ τ₀
      (γ.source.trans (basedConnector β).2.symm) :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr ⟨above, starts⟩
  have transport := transported_marked_endpoint β γ y hy (chosenTraceTenWord t) marking
  have endpoint : c • chart (φ (shiftW originalWidth originalBase)) =
      wordSL (chosenTraceTenWord t) • τ₀ := by
    have atOne : Γ 1 = wordSL (chosenTraceTenWord t) • τ₀ :=
      (congrFun (congrArg DFunLike.coe matched) 1).trans transport
    change c • chart (φ (originalVertical originalBase 1)) = _ at atOne
    rwa [(originalVertical originalBase).target] at atOne
  have wanted : c • chart (shiftV ell (φ originalBase)) =
      wordSL (chosenTraceTenWord t) • τ₀ := by
    have explicit := chartChange_shift t h hc (φ originalBase)
    change c • chart (shiftV ell (φ originalBase)) =
      wordSL (chosenTraceTenWord t) • (c • chart (φ originalBase)) at explicit
    rw [φBase, normalizedBase] at explicit
    rw [φBase]
    exact explicit
  have φEndpoint : φ (shiftW originalWidth originalBase) = shiftV ell (φ originalBase) :=
    chart.injective ((MulAction.injective c) (endpoint.trans wanted.symm))
  exact ⟨φ, factor, templateLift_shift_of_endpoint t h hc originalWidth_pos
    (originalPullback f hF avoids) φ factor (originalPullback_vertical f hF avoids) originalBase φEndpoint⟩

/-- Same exact factorization when the word is given in the original
free/cyclic form; the connector is obtained from the provided
homotopy of closed loops. -/
theorem original_periodic_factorization_of_free_marking
    (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0, u) = wordLoop y hy (chosenTraceTenWord t) u)
    (finish : ∀ u, H (1, u) = originalImageLoop f hF avoids u)
    (closed : ∀ s, H (s, 0) = H (s, 1)) :
    ∃ φ : C(wStrip originalWidth, sourceStrip ell),
      templateMap t h hc ∘ φ = originalPullback f hF avoids ∧
      (φ : wStrip originalWidth → sourceStrip ell) ∘ shiftW originalWidth = shiftV ell ∘ φ := by
  obtain ⟨β, marking⟩ := FreeLoopMarking.exists_connector_of_free_loop_homotopy
    (wordLoop y hy (chosenTraceTenWord t)) (originalImageLoop f hF avoids) H start finish closed
  exact original_periodic_factorization_of_marking t h hc f hF avoids y hy β marking

/-- Ambient holomorphic form of equations (2) and (3), with both
the original scale and the positive period. -/
theorem original_holomorphic_periodic_lift_of_free_marking
    (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (f : ℂ → ℂ) (hF : AnalyticOnNhd ℂ f (Metric.ball 0 39)) (avoids : OmitsOnAnnulus f)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0, u) = wordLoop y hy (chosenTraceTenWord t) u)
    (finish : ∀ u, H (1, u) = originalImageLoop f hF avoids u)
    (closed : ∀ s, H (s, 0) = H (s, 1)) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (wStrip originalWidth) ∧
      MapsTo φ (wStrip originalWidth) (sourceStrip ell) ∧
      (∀ w ∈ wStrip originalWidth,
        f (zCoordinate w) = ModularLogDerivative.modularG t ThetaLambdaLaw.thetaLambda
          (IntervalReplay.exactAlpha t ell) (φ w) ∧ φ (w + verticalStep) = φ w + verticalStep ∧
        zCoordinate w * logKernel f (zCoordinate w) =
          ModularLogDerivative.sourceA t ThetaLambdaLaw.thetaLambda (IntervalReplay.exactAlpha t ell)
            (φ w) * deriv φ w) := by
  obtain ⟨lift, factor, equivariant⟩ := original_periodic_factorization_of_free_marking
    t h hc f hF avoids y hy H start finish closed
  refine ⟨ambientLift lift, fun w hw => ambientLift_analyticAt t h hc f hF avoids lift factor hw, ?_,
    fun w hw => ⟨original_lift_factorization t h hc f hF avoids lift factor hw, ?_,
      z_mul_logKernel_eq_sourceAmplitude t h hc f hF avoids lift factor hw⟩⟩
  · intro w hw
    rw [ambientLift_inside lift hw]
    exact (lift ⟨w, hw⟩).2
  · have hw' := wStrip_vertical hw
    rw [ambientLift_inside lift hw', ambientLift_inside lift hw]
    exact congrArg Subtype.val (congrFun equivariant ⟨w, hw⟩)

end
end KiwiLean.R400.GoldbergMarkedFactorization
