import KiwiLean.R033.FiniteSectionFubini

/-! Any extra selection on the first coordinate, even with auxiliary
randomness, is bounded by the event on which the section discrepancy
is positive. The resulting event depends only on the unmarked coordinate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal NNReal MeasureTheory Topology

theorem section_selector {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (σ γ : Measure X) [IsFiniteMeasure σ] [IsFiniteMeasure γ]
    (ν : Measure Y) [IsFiniteMeasure ν] (le : γ ≤ σ)
    {A B : Set (X × Y)} (ma : MeasurableSet A) (mb : MeasurableSet B) (r d : ℝ) :
    ∃ E : Set X, MeasurableSet E ∧
      r * (γ.prod ν).real A - d * (γ.prod ν).real B ≤
      r * (σ.prod ν).real (A ∩ Prod.fst ⁻¹' E) - d * (σ.prod ν).real (B ∩ Prod.fst ⁻¹' E) := by
  let f := fun (U : Set (X × Y)) x => ν.real (Prod.mk x ⁻¹' U)
  have mf {U} (m : MeasurableSet U) : Measurable (f U) :=
    (measurable_measure_prodMk_left m).ennreal_toReal
  have int {U} (m : MeasurableSet U) (τ : Measure X) [IsFiniteMeasure τ] :
      Integrable (f U) τ :=
    (integrable_const (ν.real univ)).mono' (mf m).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f U x from measureReal_nonneg)]
        exact measureReal_mono (subset_univ _))
  let D := fun x => r * f A x - d * f B x
  let E := {x | 0 ≤ D x}
  have me : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_const.mul (mf ma)).sub (measurable_const.mul (mf mb)))
  have eq (τ : Measure X) [IsFiniteMeasure τ] {S : Set X} (ms : MeasurableSet S) :
      r * (τ.prod ν).real (A ∩ Prod.fst ⁻¹' S) - d * (τ.prod ν).real (B ∩ Prod.fst ⁻¹' S) =
      ∫ x in S, D x ∂τ := by
    rw [finite_section_fubini τ ν ma ms,finite_section_fubini τ ν mb ms]
    unfold D
    rw [integral_sub ((int ma _).const_mul _) ((int mb _).const_mul _),
      integral_const_mul,integral_const_mul]
  refine ⟨E,me,?_⟩
  have full := eq γ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,Measure.restrict_univ] at full
  rw [full,eq σ me,← integral_indicator me]
  have i (τ : Measure X) [IsFiniteMeasure τ] : Integrable D τ :=
    ((int ma τ).const_mul r).sub ((int mb τ).const_mul d)
  apply le_trans _ (integral_mono_measure le (ae_of_all _ (fun x =>
    indicator_nonneg (fun _ hx => hx) x)) ((i σ).indicator me))
  apply integral_mono (i γ) ((i γ).indicator me)
  intro x
  by_cases h : x ∈ E
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact le_of_not_ge h

#print axioms section_selector
end KiwiLean.R033
