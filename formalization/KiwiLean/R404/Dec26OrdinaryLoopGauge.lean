
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A random selection from a countable table of deterministic curves
is measurable in the *two-sided* Hausdorff ensemble metric, without a
diameter cutoff or compactness of the ambient curve space. A closure
at the point at infinity does not change any of the distances. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryLoopGauge
open Set MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
variable {Ω ι Z : Type*} [MeasurableSpace Ω] [Countable ι] [PseudoEMetricSpace Z]
variable (e : ι → Z) (flag : ι → Ω → Prop) (mf : ∀ i, MeasurableSet {w | flag i w})

def chosen (w : Ω) : Set Z := e '' {i | flag i w}

include mf
theorem nearest (z : Z) : Measurable (fun w => infEDist z (chosen e flag w)) := by
  classical
  have eq (w : Ω) : infEDist z (chosen e flag w) = ⨅ i, if flag i w then edist z (e i) else ⊤ := by
    simp only [infEDist,chosen,iInf_image,mem_ofPred_eq]
    congr 1
    funext i
    by_cases h : flag i w <;> simp [h]
  simp only [eq]
  exact Measurable.iInf fun i => Measurable.ite (mf i) measurable_const measurable_const

theorem gauge_countable (D : Set Z) (dc : D.Countable) :
    Measurable (fun w => hausdorffEDist (chosen e flag w) D) := by
  classical
  let : Countable D := dc.to_subtype
  have eq (w : Ω) : hausdorffEDist (chosen e flag w) D =
      (⨆ i, if flag i w then infEDist (e i) D else 0) ⊔ ⨆ z : D, infEDist z.val (chosen e flag w) := by
    rw [hausdorffEDist_def,iSup_subtype'' D (fun z => infEDist z (chosen e flag w))]
    congr 1
    simp only [chosen,iSup_image,mem_ofPred_eq]
    congr 1
    funext i
    by_cases h : flag i w <;> simp [h]
  simp only [eq]
  exact (Measurable.iSup fun i => Measurable.ite (mf i) measurable_const measurable_const).sup
    (Measurable.iSup fun z : D => nearest e flag mf z.val)

theorem gauge [SecondCountableTopology Z] (B : Set Z) :
    Measurable (fun w => hausdorffEDist (chosen e flag w) B) := by
  obtain ⟨D,dc,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset B
  have same : closure D = closure B := subset_antisymm (closure_mono sub) (by
    simpa only [closure_closure] using closure_mono dense)
  have eq (w : Ω) : hausdorffEDist (chosen e flag w) B = hausdorffEDist (chosen e flag w) D := by
    rw [←hausdorffEDist_closure_right (s := chosen e flag w) (t := B),←same,hausdorffEDist_closure_right]
  simpa only [eq] using gauge_countable e flag mf D dc

end KiwiLean.R404.OrdinaryLoopGauge
end

