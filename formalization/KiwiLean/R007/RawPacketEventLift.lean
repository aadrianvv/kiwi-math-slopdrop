import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
/-! Read a possibly resampled local bad event in the *original* coupling space.
In particular, local estimates with a common independent auxiliary law can
be union-bounded even if those bad events depend on the very same auxiliary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real
open scoped ENNReal
theorem statistic_event_law {Ω S Y:Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]
    (P:Measure Ω) [SFinite P] (ρ:Measure Y) [SFinite ρ] (g:Ω→S) (mg:Measurable g)
    (A:Set Ω) (E:Set (S×Y)) (e:MeasurableSet E):
    (((P.restrict A).map g).prod ρ) E =
      (P.prod ρ) (((Prod.map g id) ⁻¹' E)∩(A ×ˢ univ)) ∧
    ((P.map g).prod ρ) E=(P.prod ρ) ((Prod.map g id) ⁻¹' E):=by
  have mp:Measurable (Prod.map g (id:Y→Y)):=mg.prodMap measurable_id
  have pre (μ:Measure Ω):((μ.map g).prod ρ) E=(μ.prod ρ) ((Prod.map g id) ⁻¹' E):=by
    have H:=Measure.map_prod_map μ ρ mg (measurable_id (α:=Y))
    rw [Measure.map_id] at H
    exact (congrArg (fun z:Measure (S×Y)=>z E) H).trans (Measure.map_apply mp e)
  constructor
  · rw [pre,Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply (mp e)]
  · exact pre P

theorem statistic_event_of_moments {S:Type*} [MeasurableSpace S] {μ ν:Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h K:ℝ≥0∞}
    (hf:h≠⊤) (kf:K≠⊤) (bound:∀(F:S→ℝ≥0∞),Measurable F→
      (∫⁻x,F x ∂ν)≤h*K*(∫⁻x,F x^(2:ℝ) ∂μ)^(1/(2:ℝ)))
    (E:Set S)(em:MeasurableSet E):
    ν.real E≤h.toReal*K.toReal*Real.sqrt (μ.real E):=by
  let F:=E.indicator (1:S→ℝ≥0∞)
  have m:Measurable F:=measurable_const.indicator em
  have one:(fun x=>(F x)^(2:ℝ))=F:=by funext x;by_cases b:x∈E <;> simp [F,b]
  have H:=bound F m
  rw [one] at H
  change (∫⁻x,E.indicator 1 x ∂ν) ≤ h*K*((∫⁻x,E.indicator 1 x ∂μ)^(1/(2:ℝ))) at H
  simp only [lintegral_indicator_one em] at H
  have right:h*K*(μ E)^(1/(2:ℝ))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf kf) (by finiteness)
  have J:=ENNReal.toReal_mono right H
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_rpow,Real.sqrt_eq_rpow,one_div] using J
#print axioms statistic_event_law
#print axioms statistic_event_of_moments
end KiwiLean.R007.Gaussian
