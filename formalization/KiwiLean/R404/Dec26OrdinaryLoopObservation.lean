
import KiwiLean.R404.Dec26OrdinaryLoopGauge

/-! No independent source measurability assumption is needed on a
coded loop ensemble whose law is defined with the actual two-sided
ensemble metric. All closed-set preimages are measurable, even if a
closed null set is not compact. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryLoopGauge
open Set MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
variable {Ω ι Z E : Type*} [MeasurableSpace Ω] [Countable ι] [PseudoEMetricSpace Z]
    [SecondCountableTopology Z] [PseudoEMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]

theorem measurable_from_dist (F : Ω → E) (hd : ∀ y : E, Measurable (fun w => edist (F w) y)) :
    Measurable F := by
  apply measurable_of_isClosed
  intro B closed
  obtain ⟨D,dc,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset B
  let : Countable D := dc.to_subtype
  have same : closure D = B := subset_antisymm (closure_minimal sub closed) dense
  have eq (w : Ω) : infEDist (F w) B = ⨅ y : D, edist (F w) y.val := by
    rw [←same,infEDist_closure,infEDist,iInf_subtype'' D (fun y => edist (F w) y)]
  have m : Measurable fun w => infEDist (F w) B := by
    simp only [eq]
    exact Measurable.iInf fun y : D => hd y.val
  have hit : F ⁻¹' B = {w | infEDist (F w) B = 0} := by
    ext w
    exact mem_iff_infEDist_zero_of_closed closed
  rw [hit]
  exact measurableSet_eq_fun m measurable_const

theorem borel_ensemble (e : ι → Z) (flag : ι → Ω → Prop) (mf : ∀ i, MeasurableSet {w | flag i w})
    (F : Ω → E) (repr : E → Set Z)
    (formula : ∀ w y, edist (F w) y = hausdorffEDist (chosen e flag w) (repr y)) : Measurable F := by
  apply measurable_from_dist
  intro y
  simp only [formula]
  exact gauge e flag mf (repr y)

#print axioms borel_ensemble
end KiwiLean.R404.OrdinaryLoopGauge
end
