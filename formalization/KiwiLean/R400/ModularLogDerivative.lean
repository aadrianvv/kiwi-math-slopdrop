module

public import KiwiLean.R400.JacobiGoldberg

@[expose] public section

/-!
# R400: exact chain from the modular lambda input to the sampled D

Source PROOF.md:63–67, 80–89 and 162–178. The only modular input
here is for the same lambda map used in G: it avoids 0 and 1, has the
theta ratio in line 89, and satisfies the exact complex differential
law in that line. This file proves both signs of (4) and differentiates
on a neighborhood of each point, including both edges of the closed
Fourier strip rectangle. It does not prove the modular lambda laws,
the strip lifting, or any winding/argument-principle consequence.
-/

namespace KiwiLean.R400.ModularLogDerivative

open IntervalReplay SampleD JacobiProduct StripAmplitude StripGeometry JacobiGoldberg
open Set Filter
open scoped Topology
noncomputable section

/-- The exact not-yet-supplied modular information in line 89, phrased
for the lambda map used by the lift. Multiplying the theta ratio by the
nonzero theta3 fourth power gives ratio_cross_mul. -/
structure ModularLambdaData (lambdaMap : ℂ → ℂ) : Prop where
  avoids : ∀ τ ∈ upper, lambdaMap τ ≠ 0 ∧ lambdaMap τ ≠ 1
  ratio_cross_mul : ∀ τ ∈ upper, thetaSeries 1 τ ^ 4 * lambdaMap τ = thetaSeries 2 τ ^ 4
  derivative : ∀ τ ∈ upper, HasDerivAt lambdaMap
    (Complex.I * (Real.pi : ℂ) * thetaSeries 1 τ ^ 4 * lambdaMap τ * (1 - lambdaMap τ)) τ

def modularG (t : ℕ) (lambdaMap : ℂ → ℂ) (alpha v : ℂ) : ℂ :=
  let g := lambdaMap (tauCurve alpha v)
  if t = 1 then g else (g - 1) / g

def sourceA (t : ℕ) (lambdaMap : ℂ → ℂ) (alpha v : ℂ) : ℂ :=
  deriv (modularG t lambdaMap alpha) v /
    (modularG t lambdaMap alpha v * (modularG t lambdaMap alpha v - 1))

def sourceD (t : ℕ) (lambdaMap : ℂ → ℂ) (ell : ℝ) : ℂ → ℂ :=
  logDeriv (sourceA t lambdaMap (exactAlpha t ell))

def thetaAConstant (t : ℕ) : ℂ :=
  if t = 1 then -(Complex.I * (Real.pi : ℂ)) else Complex.I * (Real.pi : ℂ)

def thetaA (t : ℕ) (alpha v : ℂ) : ℂ :=
  thetaAConstant t * (exactDerivative alpha (Complex.exp (alpha * v)) *
    thetaSeries t (tauCurve alpha v) ^ 4)

private theorem thetaAConstant_nonzero (t : ℕ) : thetaAConstant t ≠ 0 := by
  have c : Complex.I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by
    exact_mod_cast Real.pi_ne_zero)
  unfold thetaAConstant
  split
  · exact neg_ne_zero.mpr c
  · exact c

private theorem thetaSeries_second {t : ℕ} (second : t ≠ 1) : thetaSeries t = thetaSeries 2 := by
  have c : thetaCoefficient t = thetaCoefficient 2 := by
    funext n
    simp [thetaCoefficient, second]
  have p : thetaPrefactor t = thetaPrefactor 2 := by
    funext z
    simp [thetaPrefactor, second]
  funext z
  simp only [thetaSeries, c, p]

private theorem first_quotient {g derivativeValue : ℂ} (nonzero : g ≠ 0) (notOne : g ≠ 1) :
    (derivativeValue * g * (1 - g)) / (g * (g - 1)) = -derivativeValue := by
  field_simp [nonzero, sub_ne_zero.mpr notOne]
  ring

/-- The Mobius transform G=(g-1)/g changes G'/(G(G-1)) to g'/(1-g),
with no additional sign. -/
private theorem transformed_quotient {g : ℂ → ℂ} {v derivativeValue : ℂ}
    (hg : HasDerivAt g derivativeValue v) (nonzero : g v ≠ 0) (notOne : g v ≠ 1) :
    deriv (fun w => (g w - 1) / g w) v /
      (((g v - 1) / g v) * (((g v - 1) / g v) - 1)) = derivativeValue / (1 - g v) := by
  have h := (hg.sub_const 1).div hg nonzero
  have dd : deriv (fun w => (g w - 1) / g w) v =
      (derivativeValue * g v - (g v - 1) * derivativeValue) / g v ^ 2 := h.deriv
  rw [dd]
  field_simp [nonzero, sub_ne_zero.mpr notOne, sub_ne_zero.mpr (Ne.symm notOne)]
  ring

/-- Equation (4), with the correct prefactor for each branch. -/
theorem sourceA_eq_thetaA (t : ℕ) (lambdaMap : ℂ → ℂ) (modular : ModularLambdaData lambdaMap)
    {alpha v : ℂ} (domain : Complex.exp (alpha * v) - Complex.I ≠ 0)
    (upperTau : tauCurve alpha v ∈ upper) :
    sourceA t lambdaMap alpha v = thetaA t alpha v := by
  let g : ℂ → ℂ := fun w => lambdaMap (tauCurve alpha w)
  let m : ℂ := Complex.I * (Real.pi : ℂ) * exactDerivative alpha (Complex.exp (alpha * v))
  let K : ℂ := thetaSeries 1 (tauCurve alpha v) ^ 4
  have gDomain := modular.avoids _ upperTau
  have dg : HasDerivAt g ((m * K) * g v * (1 - g v)) v := by
    convert (modular.derivative _ upperTau).comp v (tauCurve_hasDerivAt alpha v domain) using 1
    · rfl
    · unfold m K g
      ring
  by_cases first : t = 1
  · subst t
    have gEq : modularG 1 lambdaMap alpha = g := by funext w; rfl
    unfold sourceA thetaA
    rw [gEq, dg.deriv, first_quotient gDomain.1 gDomain.2]
    unfold thetaAConstant m K
    simp only [ite_true]
    ring
  · have gEq : modularG t lambdaMap alpha = fun w => (g w - 1) / g w := by
      funext w
      simp [modularG, first, g]
    unfold sourceA thetaA
    rw [gEq, transformed_quotient dg gDomain.1 gDomain.2]
    have subNZ : 1 - g v ≠ 0 := sub_ne_zero.mpr (Ne.symm gDomain.2)
    rw [mul_div_cancel_right₀ _ subNZ, mul_assoc m K (g v)]
    change m * (thetaSeries 1 (tauCurve alpha v) ^ 4 * lambdaMap (tauCurve alpha v)) = _
    rw [modular.ratio_cross_mul _ upperTau, thetaSeries_second first]
    unfold thetaAConstant m
    simp only [ite_eq_right first]
    ring

private theorem sourceAlpha_nonzero (t : ℕ) {ell : ℝ} (value : Real.cosh ell = 5) :
    exactAlpha t ell ≠ 0 := by
  have ellNZ : ell ≠ 0 := by
    rintro rfl
    norm_num at value
  have signNZ : caseSign t ≠ 0 := by
    by_cases first : t = 1 <;> simp [caseSign, first]
  have scalarNZ : ((caseSign t : ℝ) * ell / Real.pi) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast signNZ) ellNZ) Real.pi_ne_zero
  unfold exactAlpha
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast scalarNZ)

private theorem derivative_nonzero {alpha v : ℂ}
    (alphaNZ : alpha ≠ 0) (domain : Complex.exp (alpha * v) - Complex.I ≠ 0) :
    exactDerivative alpha (Complex.exp (alpha * v)) ≠ 0 := by
  have sqrtPos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have sqrtNZ : (Real.sqrt 6 : ℂ) ≠ 0 := by exact_mod_cast sqrtPos.ne'
  unfold exactDerivative
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) sqrtNZ) alphaNZ)
    (Complex.exp_ne_zero _)) (mul_ne_zero domain domain)

theorem thetaA_logDeriv_eq (t : ℕ) {alpha v : ℂ}
    (alphaNZ : alpha ≠ 0) (domain : Complex.exp (alpha * v) - Complex.I ≠ 0)
    (upperTau : tauCurve alpha v ∈ upper) :
    logDeriv (thetaA t alpha) v =
      exactLogRate alpha (Complex.exp (alpha * v)) +
        4 * exactDerivative alpha (Complex.exp (alpha * v)) * Complex.I * (Real.pi : ℂ) *
          thetaRatio t (exactNome (tauCurve alpha v)) := by
  let τ := tauCurve alpha
  let slope := fun w : ℂ => exactDerivative alpha (Complex.exp (alpha * w))
  let thetaAlong := fun w => thetaSeries t (τ w)
  have tauDeriv := tauCurve_hasDerivAt alpha v domain
  have primeDeriv := tauPrimeCurve_hasDerivAt alpha v domain
  have primeNZ := derivative_nonzero alphaNZ domain
  have seriesNZ : thetaSeries t (τ v) ≠ 0 := by
    rw [jacobiSeriesIdentity t upperTau]
    exact thetaProduct_ne_zero t upperTau
  have seriesDiff : DifferentiableAt ℂ (thetaSeries t) (τ v) := by
    unfold thetaSeries
    exact (thetaPrefactor_differentiable t _).fun_mul
      (thetaSeriesCore_hasDerivAt t upperTau).differentiableAt
  have compositionDiff : DifferentiableAt ℂ thetaAlong v :=
    seriesDiff.comp v tauDeriv.differentiableAt
  have alongLog : logDeriv thetaAlong v = logDeriv (thetaSeries t) (τ v) * slope v := by
    change logDeriv (thetaSeries t ∘ τ) v = _
    rw [logDeriv_comp seriesDiff tauDeriv.differentiableAt, tauDeriv.deriv]
  have slopeLog : logDeriv slope v = exactLogRate alpha (Complex.exp (alpha * v)) := by
    rw [logDeriv_apply]
    change deriv slope v / exactDerivative alpha (Complex.exp (alpha * v)) = _
    rw [← tauDeriv.deriv]
    exact exactLogRate_eq_logDeriv_tauPrime alpha v alphaNZ domain
  change logDeriv (fun w => thetaAConstant t * (slope w * thetaAlong w ^ 4)) v = _
  rw [logDeriv_const_mul v _ (thetaAConstant_nonzero t),
    logDeriv_fun_mul (f := slope) (g := fun w => thetaAlong w ^ 4)
      v primeNZ (pow_ne_zero 4 seriesNZ) primeDeriv.differentiableAt (compositionDiff.fun_pow 4),
    logDeriv_fun_pow compositionDiff 4, slopeLog, alongLog,
    logDeriv_thetaSeries_eq t (jacobiSeriesIdentity t) upperTau]
  change _ + (4 : ℂ) * ((Complex.I * (Real.pi : ℂ) * thetaRatio t (exactNome (τ v))) * slope v) = _
  unfold τ slope
  ring

/-- The exact EqOn input expected by JacobiGoldberg is now obtained from
the modular law, not assumed. Upper-half-plane membership and the
Möbius denominator are propagated to a full neighborhood before the
outer logarithmic differentiation. -/
theorem sourceD_agrees_series (t : ℕ) (lambdaMap : ℂ → ℂ)
    (modular : ModularLambdaData lambdaMap) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    Set.EqOn (sourceD t lambdaMap ell) (seriesFormula t ell) centralRectangle := by
  intro v hv
  let alpha := exactAlpha t ell
  have Ypos : 0 < (tauCurve alpha v).im :=
    (by norm_num : (0 : ℝ) < 1 / 10).trans ((sourceGeometry t nonneg value v hv).1)
  have hUpper : tauCurve alpha v ∈ upper := Ypos
  have domain : Complex.exp (alpha * v) - Complex.I ≠ 0 := by
    intro bad
    have atPole := sub_eq_zero.mp bad
    have h : (tauCurve alpha v).im = 0 := by
      unfold tauCurve exactTau
      rw [atPole]
      simp
    exact Ypos.ne' h
  have cU : Continuous (fun w : ℂ => Complex.exp (alpha * w) - Complex.I) := by fun_prop
  have cTau := (tauCurve_hasDerivAt alpha v domain).continuousAt
  have aroundU : ∀ᶠ w in 𝓝 v, Complex.exp (alpha * w) - Complex.I ≠ 0 :=
    cU.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds domain)
  have aroundTau : ∀ᶠ w in 𝓝 v, tauCurve alpha w ∈ upper :=
    cTau.preimage_mem_nhds (isOpen_upper.mem_nhds hUpper)
  have localEquality : sourceA t lambdaMap alpha =ᶠ[𝓝 v] thetaA t alpha := by
    filter_upwards [aroundU, aroundTau] with w wu wt
    exact sourceA_eq_thetaA t lambdaMap modular wu wt
  change logDeriv (sourceA t lambdaMap alpha) v = _
  rw [(logDeriv_congr_nhds localEquality).eq_of_nhds,
    thetaA_logDeriv_eq t (sourceAlpha_nonzero t value) domain hUpper]
  rfl

/-- Feed the actual modular D into the 3000 pointwise theorem without
reassuming theta product, geometry, or a sampled-value identity. -/
theorem sourceD_pointwiseStrip (t : ℕ) (lambdaMap : ℂ → ℂ)
    (modular : ModularLambdaData lambdaMap) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    (periodic : StripFourier.VerticallyPeriodic (sourceD t lambdaMap ell)) :
    StripFourier.PointwiseStripBound (sourceD t lambdaMap ell) :=
  pointwiseStrip_of_seriesAgreement t nonneg value _ periodic
    (sourceD_agrees_series t lambdaMap modular nonneg value)

end
end KiwiLean.R400.ModularLogDerivative
