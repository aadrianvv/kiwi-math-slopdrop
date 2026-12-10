module

public import KiwiLean.Wave36_4Support.Wave36_4Tagged
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory ProbabilityTheory Set Real
namespace KiwiLean.Wave36_4

noncomputable def clock : Measure ℝ := expMeasure 1
instance : IsProbabilityMeasure clock := isProbabilityMeasure_expMeasure one_pos

theorem clock_survival (x : ℝ) (hx : 0 ≤ x) : clock.real (Ioi x) = exp (-x) := by
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
    ← cdf_eq_real,clock,cdf_expMeasure_eq one_pos,ite_eq_left hx,one_mul]
  ring

/-- Two independent rate-one clocks encode, respectively, silence of the
tag output for time y and absence of left-strip marks in area r*y. -/
def clockEvent (A : Set ℝ) (y : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ∈ A ∩ Ioi 0 ∧ y < p.2.1 ∧ p.1*y < p.2.2}

theorem clockEvent_measurable {A : Set ℝ} (hA : MeasurableSet A) (y : ℝ) :
    MeasurableSet (clockEvent A y) := by
  refine ((measurable_fst (β := ℝ × ℝ)) (hA.inter measurableSet_Ioi)).inter ?_
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.mul_const _) (measurable_snd.comp measurable_snd))

theorem independent_clock_probability (A : Set ℝ) (hA : MeasurableSet A)
    (y : ℝ) (hy : 0 ≤ y) :
    (clock.prod (clock.prod clock)).real (clockEvent A y) =
      ∫ r in A ∩ Ioi 0, exp (-r) * exp (-y) * exp (-(r*y)) := by
  classical
  let B := A ∩ Ioi (0 : ℝ)
  have hB : MeasurableSet B := hA.inter measurableSet_Ioi
  let f : ℝ → ℝ≥0∞ := fun r => clock.prod clock (Prod.mk r ⁻¹' clockEvent A y)
  have hm : Measurable f := measurable_measure_prodMk_left (clockEvent_measurable hA y)
  have hE (r : ℝ) : f r = if r ∈ B then clock (Ioi y) * clock (Ioi (r*y)) else 0 := by
    by_cases hr : r ∈ B
    · rw [ite_eq_left hr]
      change clock.prod clock (Prod.mk r ⁻¹' clockEvent A y) = _
      rw [show Prod.mk r ⁻¹' clockEvent A y = Ioi y ×ˢ Ioi (r*y) by
        ext p; simp [clockEvent,show r ∈ A ∧ 0 < r from hr]]
      exact Measure.prod_prod _ _
    · rw [ite_eq_right hr]
      change clock.prod clock (Prod.mk r ⁻¹' clockEvent A y) = _
      rw [show Prod.mk r ⁻¹' clockEvent A y = ∅ by
        ext p; exact iff_false_intro (fun h => hr h.1)]
      exact measure_empty
  change ((clock.prod (clock.prod clock)) (clockEvent A y)).toReal = _
  rw [Measure.prod_apply (clockEvent_measurable hA y)]
  change (∫⁻ r, f r ∂clock).toReal = _
  rw [← integral_toReal hm.aemeasurable (.of_forall (fun _ => measure_lt_top _ _))]
  have HF : (fun r => (f r).toReal) =
      B.indicator (fun r => exp (-y)*exp (-(r*y))) := by
    funext r
    rw [hE]
    by_cases hr : r ∈ B
    · rw [ite_eq_left hr,indicator_of_mem hr,ENNReal.toReal_mul]
      exact congrArg₂ (·*·) (clock_survival y hy)
        (clock_survival (r*y) (mul_nonneg hr.2.le hy))
    · rw [ite_eq_right hr,indicator_of_notMem hr,ENNReal.toReal_zero]
  rw [HF,integral_indicator hB]
  change (∫ r in B, exp (-y) * exp (-(r*y)) ∂volume.withDensity (exponentialPDF 1)) = _
  have hPDF : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hTop : ∀ᵐ r ∂volume.restrict B, exponentialPDF 1 r < ∞ :=
    .of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hPDF hTop _ hB]
  apply setIntegral_congr_fun hB
  intro r hr
  have hp : 0 < r := hr.2
  simp only [exponentialPDF_of_nonneg hp.le,one_mul,ENNReal.toReal_ofReal (exp_nonneg _),
    smul_eq_mul]
  ring

#print axioms independent_clock_probability
end KiwiLean.Wave36_4
