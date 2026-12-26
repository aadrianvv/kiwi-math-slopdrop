import KiwiLean.R033.WindowRegroup

/-! Retaining a test on the second sign leaves a dominated submeasure
on the first lower path. No smoothness assumption is made on the mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev TwoPaths := C(ℝ,ℝ) × C(ℝ,ℝ)

def otherPath (z : TwoPaths × C(ℝ,ℝ)) := z.1.2 + z.2
def lowerPath (z : TwoPaths × C(ℝ,ℝ)) := z.1.1

theorem otherPath_meas : Measurable otherPath :=
  (show Continuous otherPath by unfold otherPath; fun_prop).measurable

theorem lowerPath_meas : Measurable lowerPath := measurable_fst.comp measurable_fst

def selectedLower (σ : Measure TwoPaths) (ν : Measure C(ℝ,ℝ)) (T : Set C(ℝ,ℝ)) :=
  ((σ.prod ν).restrict (otherPath ⁻¹' T)).map lowerPath

variable {σ : Measure TwoPaths} {ρ ν : Measure C(ℝ,ℝ)}

instance (σ : Measure TwoPaths) (ν : Measure C(ℝ,ℝ)) [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (T : Set C(ℝ,ℝ)) : IsFiniteMeasure (selectedLower σ ν T) := by
  unfold selectedLower
  infer_instance

theorem selectedLower_le [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (dom : σ ≤ ρ.prod ρ) {T : Set C(ℝ,ℝ)} (mt : MeasurableSet T) :
    selectedLower σ ν T ≤ (pathSumLaw ρ ν) T • ρ := by
  have p : MeasurePreserving addPaths (ρ.prod ν) (pathSumLaw ρ ν) := ⟨addPaths_meas,rfl⟩
  have q : MeasurePreserving (fun z => (lowerPath z,otherPath z)) ((ρ.prod ρ).prod ν)
      (ρ.prod (pathSumLaw ρ ν)) :=
    ((MeasurePreserving.id ρ).prod p).comp (measurePreserving_prodAssoc ρ ρ ν)
  apply Measure.le_iff.mpr
  intro U mu
  rw [selectedLower,Measure.map_apply lowerPath_meas mu,Measure.restrict_apply (lowerPath_meas mu),
    Measure.smul_apply,smul_eq_mul,mul_comm,← Measure.prod_prod,← q.measure_preimage
      (mu.prod mt).nullMeasurableSet]
  exact (Measure.prod_mono dom (le_refl ν)) _


def pairOutput (z : TwoPaths × TwoPaths) : TwoPaths := (z.1.1 + z.2.1,z.1.2 + z.2.2)

theorem pairOutput_meas : Measurable pairOutput :=
  (show Continuous pairOutput by unfold pairOutput; fun_prop).measurable

def pairTotal (σ : Measure TwoPaths) (ν : Measure C(ℝ,ℝ)) :=
  (σ.prod (ν.prod ν)).map pairOutput

theorem pairTotal_prod [IsFiniteMeasure σ] [IsProbabilityMeasure ν]
    {U T : Set C(ℝ,ℝ)} (mu : MeasurableSet U) (mt : MeasurableSet T) :
    pairTotal σ ν (U ×ˢ T) = pathSumLaw (selectedLower σ ν T) ν U := by
  let W := (σ.prod ν).prod ν
  let Z := (TwoPaths × C(ℝ,ℝ)) × C(ℝ,ℝ)
  let a := fun z : Z => (z.1.1,(z.2,z.1.2))
  have p : MeasurePreserving a W (σ.prod (ν.prod ν)) :=
    ((MeasurePreserving.id σ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc σ ν ν)
  let S := otherPath ⁻¹' T
  let b := Prod.map lowerPath (@id C(ℝ,ℝ))
  have q : MeasurePreserving b (W.restrict (S ×ˢ univ)) ((selectedLower σ ν T).prod ν) := by
    have low : MeasurePreserving lowerPath ((σ.prod ν).restrict S) (selectedLower σ ν T) :=
      ⟨lowerPath_meas,rfl⟩
    unfold W
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact low.prod (MeasurePreserving.id ν)
  rw [pairTotal,pathSumLaw,Measure.map_apply pairOutput_meas (mu.prod mt),
    Measure.map_apply addPaths_meas mu,← p.measure_preimage
      (pairOutput_meas (mu.prod mt)).nullMeasurableSet,
    ← q.measure_preimage (addPaths_meas mu).nullMeasurableSet,
    Measure.restrict_apply (q.measurable (addPaths_meas mu))]
  congr 1
  ext z
  change _ ∧ _ ↔ _ ∧ _ ∧ z.2 ∈ (univ : Set C(ℝ,ℝ))
  rw [and_iff_left (mem_univ _)]
  rfl

#print axioms selectedLower_le
#print axioms pairTotal_prod
end KiwiLean.R033
