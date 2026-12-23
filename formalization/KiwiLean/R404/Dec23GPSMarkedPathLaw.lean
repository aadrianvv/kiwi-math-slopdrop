import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import KiwiLean.R404.Dec23GPSCadlagMarks
import KiwiLean.R404.Dec23GPSCalibration

/-! The exact microscopic law is on actual càdlàg paths, using the
coordinate sigma-field; no topology or law of continuum paths is assumed.
The evaluation identity holds for any fixed measurable continuous encoding. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace KiwiLean.R404.Triangular.GPSMarks

abbrev Path (S : Type*) [TopologicalSpace S] := {f : ℝ → S // IsCadlag f}

def markedPath {S : Type*} [TopologicalSpace S] {e : Config → S} (he : Continuous e)
    (r : ℝ) (hr : 0 ≤ r) (m : Marks) : Path S :=
  ⟨fun t => e (process r hr m t),encoded_isCadlag he r hr m⟩

theorem measurable_markedPath {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {e : Config → S} (he : Continuous e) (hMe : Measurable e) (r : ℝ) (hr : 0 ≤ r) :
    Measurable (markedPath he r hr) :=
  (Measurable.of_eval (fun t => hMe.comp (measurePreserving_configuration (biasAt r hr t)).measurable)).subtype_mk

def markedPathLaw {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {e : Config → S} (he : Continuous e) (hMe : Measurable e) (r : ℝ) (hr : 0 ≤ r) :
    ProbabilityMeasure (Path S) :=
  ⟨markLaw.map (markedPath he r hr),
   (Measure.isProbabilityMeasure_map_iff (measurable_markedPath he hMe r hr).aemeasurable).mpr inferInstance⟩

theorem markedPathLaw_slice {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {e : Config → S} (he : Continuous e) (hMe : Measurable e) (r : ℝ) (hr : 0 < r)
    (p : Bias) (hp : (p : ℝ) ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (fun x : Path S => x.val (signedLogTime r p))
      (markedPathLaw he hMe r hr.le : Measure (Path S)) ((siteLaw p).map e) := by
  have hev : Measurable (fun x : Path S => x.val (signedLogTime r p)) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  refine ⟨hev,?_⟩
  change (markLaw.map (markedPath he r hr.le)).map _ = _
  rw [Measure.map_map hev (measurable_markedPath he hMe r hr.le)]
  change markLaw.map (e ∘ fun m => process r hr.le m (signedLogTime r p)) = _
  rw [← Measure.map_map hMe (signedLogTime_slice hr p hp).measurable,(signedLogTime_slice hr p hp).map_eq]

#print axioms markedPathLaw_slice
end KiwiLean.R404.Triangular.GPSMarks
