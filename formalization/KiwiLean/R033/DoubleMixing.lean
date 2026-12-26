import KiwiLean.R033.ContinuityRectangles
import KiwiLean.R033.WindowMixing

/-! Doubling the mass of a selected event preserves a weak limit as
soon as the selection decorrelates on all continuity rectangles. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace
open scoped ENNReal NNReal MeasureTheory Topology

theorem twiceEvent_tendsto_of_mixing {Ω : Type} [MeasurableSpace Ω]
    {W : ℕ → ProbabilityMeasure Ω} {A B : ℕ → Set Ω} (mb : ∀ n, MeasurableSet (B n))
    {b : ℝ} (raw : Tendsto (fun n => (W n : Measure Ω).real (B n)) atTop (𝓝 b))
    (mix : Tendsto (fun n => (W n : Measure Ω).real (A n ∩ B n) -
      b * (W n : Measure Ω).real (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => (twiceEvent (W n) (A n) : Measure Ω).real (B n)) atTop (𝓝 b) := by
  let d := fun n => 1 + (W n : Measure Ω).real (A n)
  let e := fun n => (W n : Measure Ω).real (B n) - b +
    ((W n : Measure Ω).real (A n ∩ B n) - b * (W n : Measure Ω).real (A n))
  have small : Tendsto e atTop (𝓝 0) := by
    simpa only [sub_self,zero_add] using (raw.sub_const b).add mix
  have frac : Tendsto (fun n => e n / d n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by simpa using small.norm
    refine squeeze_zero_norm (fun n => ?_) h
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right measureReal_nonneg).trans (le_abs_self _))
  have lim := frac.add_const b
  rw [zero_add] at lim
  apply lim.congr
  intro n
  rw [twiceEvent_real _ _ (mb n),inter_comm (B n)]
  unfold d e
  have hp : 0 < 1 + (W n : Measure Ω).real (A n) := by positivity
  field_simp
  ring

theorem rectangle_mixing {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {W : ℕ → ProbabilityMeasure Ω} {z : ℕ → Ω → X × Y} (mz : ∀ n, Measurable (z n))
    {A : ℕ → Set Ω} {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (rect : ∀ B ∈ continuityTests (μ : Measure X), ∀ D ∈ continuityTests (ν : Measure Y),
      let E n := z n ⁻¹' (B ×ˢ D)
      let b := (μ : Measure X).real B * (ν : Measure Y).real D
      Tendsto (fun n => (W n : Measure Ω).real (E n)) atTop (𝓝 b) ∧
      Tendsto (fun n => (W n : Measure Ω).real (A n ∩ E n) -
        b * (W n : Measure Ω).real (A n)) atTop (𝓝 0)) :
    let Q := μ.prod ν
    Tendsto (fun n => (W n).map (z n)) atTop (𝓝 Q) ∧
      Tendsto (fun n => (twiceEvent (W n) (A n)).map (z n)) atTop (𝓝 Q) := by
  intro Q
  constructor
  · apply tendsto_product_by_rectangles
    intro B mb D md
    apply (rect B mb D md).1.congr
    intro n
    exact (congrArg ENNReal.toReal
      ((W n).map_apply' (mz n).aemeasurable (mb.1.prod md.1))).symm
  · apply tendsto_product_by_rectangles
    intro B mb D md
    obtain ⟨raw,mix⟩ := rect B mb D md
    have H := twiceEvent_tendsto_of_mixing (A:=A) (W:=W)
      (B:=fun n => z n ⁻¹' (B ×ˢ D)) (fun n => mz n (mb.1.prod md.1)) raw mix
    apply H.congr
    intro n
    exact (congrArg ENNReal.toReal
      ((twiceEvent (W n) (A n)).map_apply' (mz n).aemeasurable (mb.1.prod md.1))).symm

#print axioms rectangle_mixing
end KiwiLean.R033
