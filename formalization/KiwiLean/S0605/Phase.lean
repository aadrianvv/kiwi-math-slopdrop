module

public import KiwiLean.S0605.Normalized
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.Action.Regular

@[expose] public section

namespace KiwiLean.S0605

open MeasureTheory

noncomputable section

local instance fact6pos : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

abbrev Phase := AddCircle (6 : ℝ) × AddCircle (6 : ℝ)

noncomputable def phaseRep (x : AddCircle (6 : ℝ)) : ℝ :=
  AddCircle.equivIco 6 0 x

@[simp] theorem coe_phaseRep (x : AddCircle (6 : ℝ)) :
    (phaseRep x : AddCircle (6 : ℝ)) = x := by
  exact AddCircle.coe_equivIco

noncomputable def phasePoint (φ : Phase) : RealPoint :=
  (phaseRep φ.1, phaseRep φ.2)

noncomputable def phaseShift (t : RealPoint) (φ : Phase) : Phase :=
  (φ.1 + (t.1 : AddCircle (6 : ℝ)), φ.2 + (t.2 : AddCircle (6 : ℝ)))

theorem phaseRep_add_sub (x : AddCircle (6 : ℝ)) (t : ℝ) :
    ∃ n : ℤ, n • (6 : ℝ) = phaseRep (x + (t : AddCircle (6 : ℝ))) - (phaseRep x + t) := by
  rw [← AddCircle.coe_eq_zero_iff]
  simp

theorem phasePoint_shift (t : RealPoint) (φ : Phase) :
    ∃ q : Point, phasePoint (phaseShift t φ) = phasePoint φ + t + (6 : ℝ) • toReal q := by
  obtain ⟨n₁, hn₁⟩ := phaseRep_add_sub φ.1 t.1
  obtain ⟨n₂, hn₂⟩ := phaseRep_add_sub φ.2 t.2
  refine ⟨(n₁, n₂), ?_⟩
  apply Prod.ext
  · change phaseRep (φ.1 + (t.1 : AddCircle (6 : ℝ))) =
      phaseRep φ.1 + t.1 + 6 * (n₁ : ℝ)
    rw [zsmul_eq_mul] at hn₁
    linarith
  · change phaseRep (φ.2 + (t.2 : AddCircle (6 : ℝ))) =
      phaseRep φ.2 + t.2 + 6 * (n₂ : ℝ)
    rw [zsmul_eq_mul] at hn₂
    linarith

theorem normalizedRed_phaseShift (t : RealPoint) (φ : Phase) :
    NormalizedRed (phasePoint (phaseShift t φ)) =
      translateSet t (NormalizedRed (phasePoint φ)) := by
  obtain ⟨q, hq⟩ := phasePoint_shift t φ
  rw [hq, normalizedRed_add_period, normalizedRed_add]

theorem normalizedBlue_phaseShift (t : RealPoint) (φ : Phase) :
    NormalizedBlue (phasePoint (phaseShift t φ)) =
      translateSet t (NormalizedBlue (phasePoint φ)) := by
  obtain ⟨q, hq⟩ := phasePoint_shift t φ
  rw [hq, normalizedBlue_add_period, normalizedBlue_add]

noncomputable def circleProbability : Measure (AddCircle (6 : ℝ)) :=
  (ENNReal.ofReal 6)⁻¹ • volume

instance : IsProbabilityMeasure circleProbability := by
  constructor
  rw [circleProbability, Measure.smul_apply, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : MeasureTheory.Measure.IsAddLeftInvariant circleProbability := by
  constructor
  intro g
  unfold circleProbability
  rw [Measure.map_smul _ (measurable_const_add g).aemeasurable,
    map_add_left_eq_self volume g]

instance : MeasureTheory.Measure.IsAddRightInvariant circleProbability := by
  constructor
  intro g
  unfold circleProbability
  rw [Measure.map_smul _ (measurable_add_const g).aemeasurable,
    map_add_right_eq_self volume g]

noncomputable def phaseMeasure : Measure Phase :=
  circleProbability.prod circleProbability

instance : IsProbabilityMeasure phaseMeasure := by
  unfold phaseMeasure
  infer_instance

instance : MeasureTheory.Measure.IsAddLeftInvariant phaseMeasure := by
  unfold phaseMeasure
  infer_instance

instance : MeasureTheory.Measure.IsAddRightInvariant phaseMeasure := by
  unfold phaseMeasure
  infer_instance

set_option synthInstance.maxSize 256 in
instance : ErgodicVAdd Phase Phase phaseMeasure := by
  infer_instance

noncomputable def phaseTranslation (t : RealPoint) : Phase :=
  ((t.1 : AddCircle (6 : ℝ)), (t.2 : AddCircle (6 : ℝ)))

theorem measurePreserving_phaseShift (t : RealPoint) :
    MeasurePreserving (phaseShift t) phaseMeasure phaseMeasure := by
  change MeasurePreserving (fun φ => φ + phaseTranslation t) phaseMeasure phaseMeasure
  exact measurePreserving_add_right phaseMeasure (phaseTranslation t)

theorem stationary_joint_process_event (t : RealPoint) {s : Set Phase}
    (hs : MeasurableSet s) : phaseMeasure (phaseShift t ⁻¹' s) = phaseMeasure s := by
  exact (measurePreserving_phaseShift t).measure_preimage hs.nullMeasurableSet

theorem exists_real_phaseTranslation (g : Phase) : ∃ t : RealPoint, phaseTranslation t = g := by
  refine ⟨(phaseRep g.1, phaseRep g.2), ?_⟩
  apply Prod.ext <;> simp [phaseTranslation]

theorem jointProcess_ergodic_event {s : Set Phase} (hs : MeasurableSet s)
    (hinv : ∀ t : RealPoint, phaseShift t ⁻¹' s =ᵐ[phaseMeasure] s) :
    s =ᵐ[phaseMeasure] (∅ : Set Phase) ∨ s =ᵐ[phaseMeasure] (Set.univ : Set Phase) := by
  apply Filter.eventuallyEmptyOrUniv_iff'.mp
  apply aeconst_of_forall_preimage_vadd_ae_eq Phase hs.nullMeasurableSet
  intro g
  obtain ⟨t, rfl⟩ := exists_real_phaseTranslation g
  have hfun : (fun x : Phase => phaseTranslation t +ᵥ x) = phaseShift t := by
    funext φ
    apply Prod.ext <;> simp [phaseShift, phaseTranslation, vadd_eq_add, add_comm]
  rw [hfun]
  exact hinv t

def JointProcess (φ : Phase) : Set RealPoint × Set RealPoint :=
  (NormalizedRed (phasePoint φ), NormalizedBlue (phasePoint φ))

def translateProcess (t : RealPoint) (X : Set RealPoint × Set RealPoint) :
    Set RealPoint × Set RealPoint :=
  (translateSet t X.1, translateSet t X.2)

theorem jointProcess_shift (t : RealPoint) (φ : Phase) :
    JointProcess (phaseShift t φ) = translateProcess t (JointProcess φ) := by
  apply Prod.ext
  · exact normalizedRed_phaseShift t φ
  · exact normalizedBlue_phaseShift t φ

theorem no_planarRedMatching_jointProcess (φ : Phase) (m : RealPoint → RealPoint) :
    PlanarRedMatching (JointProcess φ).1 (JointProcess φ).2 m → False := by
  exact not_planarRedMatching_normalized (phasePoint φ) m

theorem jointProcess_disjoint (φ : Phase) :
    Disjoint (JointProcess φ).1 (JointProcess φ).2 := by
  exact normalizedRedBlue_disjoint (phasePoint φ)

end

end KiwiLean.S0605
