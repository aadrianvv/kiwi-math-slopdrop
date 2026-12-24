import Mathlib.MeasureTheory.Measure.Real
import KiwiLean.R007.MovingEventStability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
/-! An arbitrary independent sum-noise channel or array of uniform
samplers can be adjoined to a setwise-convergent rare-event law.
Actual joint tests need not be rectangles, and may refer to both channels.
Their limit does not require the sampler to be a continuous function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

theorem independent_setwise_marks {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q:ℝ→Measure X) [∀t,IsFiniteMeasure (Q t)] (V:Measure X) [IsFiniteMeasure V]
    (ρ:Measure Y) [IsProbabilityMeasure ρ]
    (lim:∀A,MeasurableSet A→Tendsto (fun t=>(Q t).real A) atTop (𝓝 (V.real A)))
    (E:Set (X×Y)) (me:MeasurableSet E):
    Tendsto (fun t=>((Q t).prod ρ).real E) atTop (𝓝 ((V.prod ρ).real E)):=by
  let S:=fun y:Y=>(fun x:X=>(x,y)) ⁻¹' E
  have sm(y):MeasurableSet (S y):=measurable_prodMk_right me
  let C:=V.real univ+1
  have coarse:∀ᶠ t:ℝ in atTop,(Q t).real univ<C:=
    (lim univ .univ).eventually_lt_const (by dsimp [C];linarith)
  have bound:∀ᶠ t:ℝ in atTop,∀ᵐy ∂ρ,Q t (S y)≤ENNReal.ofReal C:=by
    filter_upwards [coarse] with t small
    apply ae_of_all;intro y
    simpa only [ofReal_measureReal (μ:=Q t) (s:=S y)] using
      ENNReal.ofReal_le_ofReal ((measureReal_mono (μ:=Q t) (subset_univ (S y))).trans small.le)
  have sec(y):Tendsto (fun t=>Q t (S y)) atTop (𝓝 (V (S y))):=by
    simpa only [Function.comp_def,ofReal_measureReal] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim (S y) (sm y))
  have L:=tendsto_lintegral_filter_of_dominated_convergence (μ:=ρ)
    (F:=fun t y=>Q t (S y)) (f:=fun y=>V (S y)) (fun _=>ENNReal.ofReal C)
    (Eventually.of_forall fun t=>measurable_measure_prodMk_right (μ:=Q t) me) bound
    (by simp) (ae_of_all _ sec)
  have mass:Tendsto (fun t=>(Q t).prod ρ E) atTop (𝓝 (V.prod ρ E)):=by
    simpa only [Measure.prod_apply_symm me] using L
  exact (ENNReal.tendsto_toReal (measure_ne_top (V.prod ρ) E)).comp mass
#print axioms independent_setwise_marks
end KiwiLean.R007.Gaussian
