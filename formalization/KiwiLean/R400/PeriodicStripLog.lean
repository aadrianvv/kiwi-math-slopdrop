import KiwiLean.R400.LogFourierStripBridge
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# R400: a periodic holomorphic logarithm after removing the winding

The open vertical strip is convex, so the complex exponential covering
map gives a continuous log lift of the nowhere-zero holomorphic function.
It is holomorphic locally, by comparing with a principal logarithm near
the ratio 1. Its difference after one turn has exponential identically
one, hence is a constant integral multiple of 2πi. Removing this linear
term yields the periodic logarithm used by the Fourier estimates.
-/

open Complex Set
open scoped Topology ContinuousMap

namespace KiwiLean.R400

private noncomputable def logVerticalPeriod : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * Complex.I

private theorem periodicStrip_isOpen (width : ℝ) : IsOpen (logStrip width) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

private theorem periodicStrip_convex (width : ℝ) : Convex ℝ (logStrip width) := by
  have slab : logStrip width = Complex.reCLM.toLinearMap ⁻¹' Ioo (-width) width := by
    ext z
    change |z.re| < width ↔ -width < z.re ∧ z.re < width
    exact abs_lt
  rw [slab]
  exact (convex_Ioo _ _).linear_preimage _

private theorem periodicStrip_zero {width : ℝ} (positive : 0 < width) : (0 : ℂ) ∈ logStrip width := by
  simpa [logStrip] using positive

private theorem periodicStrip_shift {width : ℝ} {z : ℂ} (inside : z ∈ logStrip width) :
    z + logVerticalPeriod ∈ logStrip width := by
  simpa [logStrip, logVerticalPeriod, Complex.add_re, Complex.mul_re] using inside

/-- A continuous logarithm lift of a holomorphic function is holomorphic:
locally it is the old value plus the principal log of the ratio to the
current value. This only uses the principal branch at the safe point 1. -/
theorem analyticOnNhd_of_continuous_log_lift {S : Set ℂ} (openSet : IsOpen S)
    {A fullLog : ℂ → ℂ} (analytic : AnalyticOnNhd ℂ A S) (continuous : ContinuousOn fullLog S)
    (represents : EqOn (fun z => Complex.exp (fullLog z)) A S) :
    AnalyticOnNhd ℂ fullLog S := by
  intro v inside
  have atV : ContinuousAt fullLog v := continuous.continuousAt (openSet.mem_nhds inside)
  have nonzero : A v ≠ 0 := by
    rw [← represents inside]
    exact Complex.exp_ne_zero _
  let ratio (z : ℂ) := A z / A v
  have ratioAtV : ratio v = 1 := div_self nonzero
  have ratioAnalytic : AnalyticAt ℂ ratio v :=
    (analytic v inside).div analyticAt_const nonzero
  have branch : ratio v ∈ Complex.slitPlane := ratioAtV.symm ▸ Complex.one_mem_slitPlane
  have localAnalytic : AnalyticAt ℂ (fun z => fullLog v + Complex.log (ratio z)) v :=
    analyticAt_const.add (ratioAnalytic.clog branch)
  apply localAnalytic.congr
  let imagDiff (z : ℂ) := (fullLog z - fullLog v).im
  have imagAtV : ContinuousAt imagDiff v :=
    Complex.continuous_im.continuousAt.comp (atV.sub continuousAt_const)
  have allowed : Ioo (-Real.pi) Real.pi ∈ 𝓝 (imagDiff v) := isOpen_Ioo.mem_nhds (by
    simp [imagDiff, Real.pi_pos])
  filter_upwards [imagAtV.tendsto allowed, openSet.mem_nhds inside] with z close zIn
  have expRatio : Complex.exp (fullLog z - fullLog v) = ratio z := by
    have zEq : Complex.exp (fullLog z) = A z := represents zIn
    have vEq : Complex.exp (fullLog v) = A v := represents inside
    rw [Complex.exp_sub, zEq, vEq]
  have localLog : Complex.log (ratio z) = fullLog z - fullLog v :=
    expRatio ▸ Complex.log_exp close.1 close.2.le
  rw [localLog]
  ring

/-- The actual full analytic logarithm on a nowhere-zero holomorphic
strip function, with the lift normalized at zero. -/
theorem exists_analytic_log_on_strip {width : ℝ} (positive : 0 < width) {A : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ A (logStrip width))
    (nonzero : ∀ z ∈ logStrip width, A z ≠ 0) :
    ∃ fullLog : ℂ → ℂ, AnalyticOnNhd ℂ fullLog (logStrip width) ∧
      EqOn (fun z => Complex.exp (fullLog z)) A (logStrip width) ∧
      fullLog 0 = Complex.log (A 0) := by
  classical
  let origin : logStrip width := ⟨0, periodicStrip_zero positive⟩
  let _ : ContractibleSpace (logStrip width) :=
    (periodicStrip_convex width).contractibleSpace ⟨0, origin.property⟩
  let _ : LocallyPathConnectedSpace (logStrip width) :=
    (periodicStrip_isOpen width).locallyPathConnectedSpace
  let restricted : C(logStrip width, ℂ) :=
    ⟨fun z => A z, continuousOn_iff_continuous_domRestrict.1 analytic.continuousOn⟩
  have initial : Complex.exp (Complex.log (A 0)) = restricted origin :=
    Complex.exp_log (nonzero _ origin.property)
  have allowed (z : logStrip width) : restricted z ∈ ({0} : Set ℂ)ᶜ := by
    change A (z : ℂ) ∉ ({0} : Set ℂ)
    exact fun h => nonzero _ z.property (Set.mem_singleton_iff.1 h)
  obtain ⟨lift, ⟨normalized, lifted⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts restricted initial allowed
  let fullLog (z : ℂ) := if hz : z ∈ logStrip width then lift ⟨z, hz⟩ else 0
  have cont : ContinuousOn fullLog (logStrip width) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert lift.continuous using 1
    funext z
    simp [fullLog, z.property]
  have repr : EqOn (fun z => Complex.exp (fullLog z)) A (logStrip width) := by
    intro z zIn
    have atZ : Complex.exp (lift ⟨z, zIn⟩) = A z := congrFun lifted ⟨z, zIn⟩
    simpa [fullLog, zIn] using atZ
  exact ⟨fullLog, analyticOnNhd_of_continuous_log_lift (periodicStrip_isOpen width) analytic cont repr,
    repr, by simpa [fullLog, origin, periodicStrip_zero positive] using normalized⟩

/-- The logarithm's additive period is a single integer multiple of 2πi
throughout the strip. Its derivative is zero because its exponential
is identically one. -/
theorem strip_log_increment_constant {width : ℝ} (positive : 0 < width) {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : EqOn (fun z => Complex.exp (fullLog z)) A (logStrip width))
    (periodic : ∀ z ∈ logStrip width, A (z + ((2 * Real.pi : ℝ) : ℂ) * I) = A z) :
    ∃ winding : ℤ, ∀ z ∈ logStrip width,
      fullLog (z + ((2 * Real.pi : ℝ) : ℂ) * I) =
        fullLog z + (winding : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) := by
  let delta (z : ℂ) : ℂ := fullLog (z + logVerticalPeriod) - fullLog z
  have deltaAnalytic : AnalyticOnNhd ℂ delta (logStrip width) := by
    intro z zIn
    have shiftAnalytic : AnalyticAt ℂ (fun u : ℂ => u + logVerticalPeriod) z :=
      analyticAt_id.add analyticAt_const
    have composed : AnalyticAt ℂ (fun u => fullLog (u + logVerticalPeriod)) z :=
      AnalyticAt.comp (f := fun u : ℂ => u + logVerticalPeriod)
        (analytic _ (periodicStrip_shift zIn)) shiftAnalytic
    exact composed.sub (analytic z zIn)
  have deltaExp (z : ℂ) (zIn : z ∈ logStrip width) : Complex.exp (delta z) = 1 := by
    have nonzero : A z ≠ 0 := by rw [← represents zIn]; exact Complex.exp_ne_zero _
    unfold delta
    have nextEq : Complex.exp (fullLog (z + logVerticalPeriod)) = A (z + logVerticalPeriod) :=
      represents (periodicStrip_shift zIn)
    have nowEq : Complex.exp (fullLog z) = A z := represents zIn
    rw [Complex.exp_sub, nextEq, nowEq,
      show A (z + logVerticalPeriod) = A z from periodic z zIn, div_self nonzero]
  have deltaDeriv (z : ℂ) (zIn : z ∈ logStrip width) : deriv delta z = 0 := by
    have locEq : (fun _ : ℂ => 1) =ᶠ[𝓝 z] (fun u => Complex.exp (delta u)) := by
      filter_upwards [(periodicStrip_isOpen width).mem_nhds zIn] with u hu
      exact (deltaExp u hu).symm
    have derivative := ((deltaAnalytic z zIn).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
      locEq).deriv
    simpa only [deriv_const, deltaExp z zIn, one_mul] using derivative.symm
  have origin := periodicStrip_zero positive
  have constant : EqOn delta (fun _ => delta 0) (logStrip width) :=
    (periodicStrip_isOpen width).eqOn_of_deriv_eq (periodicStrip_convex width).isPreconnected
      deltaAnalytic.differentiableOn (differentiableOn_const (delta 0))
      (fun z zIn => by simp [deltaDeriv z zIn]) origin rfl
  obtain ⟨winding, value⟩ := Complex.exp_eq_one_iff.1 (deltaExp 0 origin)
  have value' : delta 0 = (winding : ℂ) * logVerticalPeriod := by
    simpa [logVerticalPeriod, Complex.ofReal_mul] using value
  exact ⟨winding, fun z zIn => (sub_eq_iff_eq_add').1 ((constant zIn).trans value')⟩

/-- Construct the actual periodic holomorphic part and supply exactly the
same Fourier table coefficients as the contour argument. The only A
inputs are holomorphy, absence of zeros, and vertical periodicity. -/
theorem exists_holomorphic_periodic_log_with_fourier {width : ℝ} (positive : 0 < width) {A : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ A (logStrip width))
    (nonzero : ∀ z ∈ logStrip width, A z ≠ 0)
    (periodic : ∀ z ∈ logStrip width, A (z + ((2 * Real.pi : ℝ) : ℂ) * I) = A z) :
    ∃ (winding : ℤ) (part : ℂ → ℂ),
      AnalyticOnNhd ℂ part (logStrip width) ∧
      (∀ z ∈ logStrip width, part (z + ((2 * Real.pi : ℝ) : ℂ) * I) = part z) ∧
      EqOn (fun z => Complex.exp ((winding : ℂ) * z + part z)) A (logStrip width) ∧
      ∀ n : ℤ, StripFourier.coefficient (stripLogDerivative A) n =
        (n : ℂ) * StripFourier.coefficient part n + if n = 0 then (winding : ℂ) else 0 := by
  obtain ⟨fullLog, fullAnalytic, repr, _⟩ := exists_analytic_log_on_strip positive analytic nonzero
  obtain ⟨winding, increment⟩ := strip_log_increment_constant positive fullAnalytic repr periodic
  let part (z : ℂ) := fullLog z - (winding : ℂ) * z
  refine ⟨winding, part, ?_, ?_, ?_, ?_⟩
  · intro z zIn
    exact (fullAnalytic z zIn).sub (analyticAt_const.mul analyticAt_id)
  · intro z zIn
    unfold part
    rw [increment z zIn]
    ring
  · intro z zIn
    have identity : (winding : ℂ) * z + part z = fullLog z := by unfold part; ring
    simpa only [identity] using repr zIn
  · intro n
    have advance := increment 0 (periodicStrip_zero positive)
    have originStep : fullLog (logAxis (2 * Real.pi)) =
        fullLog (logAxis 0) + (winding : ℂ) * logAxis (2 * Real.pi) := by
      simpa [logAxis] using advance
    exact stripCoefficient_logDerivative_fourier width positive fullAnalytic repr winding originStep n

/-- The actual hypothesis bridge to the contour theorem: an analytic,
nowhere-zero A periodic on a wider strip gives both regularity and
periodicity of A'/A on the closed 1.8 strip. The numerical amplitude
bound is still separate. -/
theorem stripLogDerivative_regular_closedStrip {width : ℝ} (wider : StripFourier.width < width)
    {A : ℂ → ℂ} (analytic : AnalyticOnNhd ℂ A (logStrip width))
    (nonzero : ∀ z ∈ logStrip width, A z ≠ 0)
    (periodic : ∀ z ∈ logStrip width, A (z + ((2 * Real.pi : ℝ) : ℂ) * I) = A z) :
    DifferentiableOn ℂ (stripLogDerivative A) StripFourier.closedStrip ∧
      StripFourier.VerticallyPeriodic (stripLogDerivative A) := by
  have inside : StripFourier.closedStrip ⊆ logStrip width :=
    fun _ hz => (show _ ≤ StripFourier.width from hz).trans_lt wider
  have Danalytic : AnalyticOnNhd ℂ (stripLogDerivative A) (logStrip width) :=
    fun z hz => (analytic z hz).deriv.div (analytic z hz) (nonzero z hz)
  refine ⟨Danalytic.differentiableOn.mono inside, ?_⟩
  intro z hz
  have zIn := inside hz
  have nextDeriv : HasDerivAt A (deriv A (z + logVerticalPeriod)) (z + logVerticalPeriod) :=
    (analytic _ (periodicStrip_shift zIn)).differentiableAt.hasDerivAt
  have eqNear : A =ᶠ[𝓝 z] fun u => A (u + logVerticalPeriod) := by
    filter_upwards [(periodicStrip_isOpen width).mem_nhds zIn] with u hu
    exact (periodic u hu).symm
  have dEq := ((nextDeriv.comp_add_const z logVerticalPeriod).congr_of_eventuallyEq eqNear).deriv
  change deriv A (z + logVerticalPeriod) / A (z + logVerticalPeriod) = deriv A z / A z
  rw [show A (z + logVerticalPeriod) = A z from periodic z zIn, dEq]

end KiwiLean.R400
