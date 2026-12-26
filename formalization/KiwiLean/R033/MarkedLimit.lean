import KiwiLean.R033.DoubleMixing

/-! Product stability of asymptotic independence from moving marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace
open scoped ENNReal NNReal MeasureTheory Topology

theorem error_times_probability {Ω : Type} [MeasurableSpace Ω]
    (W : ℕ → ProbabilityMeasure Ω) (T : ℕ → Set Ω) {e : ℕ → ℝ}
    (h : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => e n * (W n : Measure Ω).real (T n)) atTop (𝓝 0) := by
  have sm : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by simpa using h.norm
  apply squeeze_zero_norm _ sm
  intro n
  rw [norm_mul,Real.norm_eq_abs ((W n : Measure Ω).real (T n)),
    abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    [MetrizableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

def MarkedLimit (W : ℕ → ProbabilityMeasure Ω) (z : ℕ → Ω → X)
    (A : ℕ → Set Ω) (Q : ProbabilityMeasure X) : Prop :=
  Tendsto (fun n => (W n).map (z n)) atTop (𝓝 Q) ∧
  Tendsto (fun n => (twiceEvent (W n) (A n)).map (z n)) atTop (𝓝 Q)

variable {W : ℕ → ProbabilityMeasure Ω} {z : ℕ → Ω → X}
    {A D : ℕ → Set Ω} {Q : ProbabilityMeasure X}

omit [SecondCountableTopology X] in
theorem MarkedLimit.price (lim : MarkedLimit W z A Q) (mz : ∀ n, Measurable (z n))
    {B : Set X} (mb : B ∈ continuityTests (Q : Measure X)) :
    let E n := z n ⁻¹' B
    let b := (Q : Measure X).real B
    Tendsto (fun n => (W n : Measure Ω).real (E n)) atTop (𝓝 b) ∧
    Tendsto (fun n => (W n : Measure Ω).real (A n ∩ E n) -
      b * (W n : Measure Ω).real (A n)) atTop (𝓝 0) := by
  intro E b
  have raw (U : ℕ → ProbabilityMeasure Ω) (h : Tendsto (fun n => (U n).map (z n)) atTop (𝓝 Q)) :
      Tendsto (fun n => (U n : Measure Ω).real (E n)) atTop (𝓝 b) := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h mb.2
    apply ((ENNReal.tendsto_toReal (measure_ne_top (Q : Measure X) B)).comp H).congr
    intro n
    exact congrArg ENNReal.toReal ((U n).map_apply' (mz n).aemeasurable mb.1)
  have old := raw W lim.1
  refine ⟨old,?_⟩
  have mix := twiceEvent_moving_mixing (P:=W) (A:=A) (B:=E)
    (fun n => mz n mb.1) old (raw _ lim.2)
  simpa only [inter_comm] using mix

theorem MarkedLimit.prod (a : MarkedLimit W z A Q) (d : MarkedLimit W z D Q)
    (mz : ∀ n, Measurable (z n)) :
    MarkedLimit (fun n => (W n).prod (W n)) (fun n => Prod.map (z n) (z n))
      (fun n => A n ×ˢ D n) (Q.prod Q) := by
  apply rectangle_mixing (fun n => (mz n).prodMap (mz n))
  intro B mb C mc
  obtain ⟨hb,ub⟩ := a.price mz mb
  obtain ⟨hc,uc⟩ := d.price mz mc
  let R n := z n ⁻¹' B
  let S n := z n ⁻¹' C
  have eq (n) : Prod.map (z n) (z n) ⁻¹' (B ×ˢ C) = R n ×ˢ S n := rfl
  have mul (n) (U V : Set Ω) : ((W n).prod (W n) : Measure (Ω × Ω)).real (U ×ˢ V) =
      (W n : Measure Ω).real U * (W n : Measure Ω).real V := by
    change ((W n : Measure Ω).prod (W n : Measure Ω)).real _ = _
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  simp only [eq,prod_inter_prod,mul]
  refine ⟨hb.mul hc,?_⟩
  have e := error_times_probability W (fun n => D n ∩ S n) ub
  have f := (error_times_probability W A uc).const_mul ((Q : Measure X).real B)
  have both := e.add f
  rw [mul_zero,add_zero] at both
  apply both.congr
  intro n
  unfold R S
  ring

#print axioms MarkedLimit.prod
end KiwiLean.R033
