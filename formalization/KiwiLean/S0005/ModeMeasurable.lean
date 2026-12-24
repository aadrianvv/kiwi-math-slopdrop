import KiwiLean.S0005.Scaling

/-! # Joint measurability of the varying-time raw observations -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

@[fun_prop] theorem Mode.measurable_H (a : Mode) : Measurable a.H := measurable_harmonic _ _

theorem Brownian.at_meas (h : Brownian μ W) (s : ℝ) : Measurable (W s) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

theorem Brownian.history_meas (h : Brownian μ W) (s : ℝ) : Measurable (history W s) :=
  Measurable.of_eval fun _ => h.at_meas _

theorem occupation_meas (h : Measurable (Function.uncurry W)) (a : Mode) :
    Measurable (fun x : ℝ × Ω => (Observations.atTime W x.1).U a x.2) := by
  let f (z : (ℝ × Ω) × ℝ) :=
    if 0 ≤ z.2 ∧ z.2 ≤ z.1.1 then a.H (W z.2 z.1.2) else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ (a.measurable_H.comp (h.comp
      (measurable_snd.prodMk measurable_fst.snd))) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have he (x : ℝ × Ω) :
      (Observations.atTime W x.1).U a x.2 = ∫ s, f (x,s) := by
    change (∫ s in Icc (0:ℝ) x.1, a.H (W s x.2)) = _
    rw [← integral_indicator measurableSet_Icc]
    simp [f, Set.indicator]
  simp_rw [he]
  exact (hf.stronglyMeasurable.integral_prod_right').measurable

theorem occupations_meas (h : Measurable (Function.uncurry W)) (I : List Mode) :
    Measurable (fun x : ℝ × Ω =>
      (I.map (fun i => (Observations.atTime W x.1).U i x.2)).prod) := by
  induction I with
  | nil => exact measurable_const
  | cons i I ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (occupation_meas h i).mul ih

theorem raw_measurable (h : Measurable (Function.uncurry W)) (a : Mode) (I : List Mode) :
    Measurable (fun x : ℝ × Ω => (Observations.atTime W x.1).raw a I x.2) :=
  (a.measurable_H.comp h).mul (occupations_meas h I)

theorem Brownian.raw_meas (h : Brownian μ W) (a : Mode) (I : List Mode) :
    Measurable (fun x : ℝ × Ω => (Observations.atTime W x.1).raw a I x.2) :=
  raw_measurable h.measurable a I

private theorem fixFirst {f : ℝ → Ω → ℂ} (h : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := h.comp (measurable_const.prodMk measurable_id)

theorem Brownian.raw_at_meas (h : Brownian μ W) (a : Mode) (I : List Mode) (s : ℝ) :
    Measurable ((Observations.atTime W s).raw a I) :=
  fixFirst (f := fun t => (Observations.atTime W t).raw a I) (h.raw_meas a I) s

#print axioms Brownian.raw_meas
end KiwiLean.S0005
