import KiwiLean.R404.Dec23RealSignedStatesFromIntegerDisk
import KiwiLean.R404.TriangularSiteLawMonotone
/-! Exact joint (not marginal) agreement of the two label conventions:
iid interval-valued marks in the ordinary GPS input and iid real-valued
uniform marks in the critical-area and signed disk measurements.
The physical order comparison is the same at each site, including ties. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory GPSMarks GPSPlane
open scoped ENNReal Topology
def realLabels (m : Marks) : Site → ℝ := fun z => (m z).val
theorem measurePreserving_realLabels : MeasurePreserving realLabels markLaw shortcutUniformProduct := by
  refine ⟨Measurable.of_eval (fun z => measurable_subtype_coe.comp (measurable_pi_apply z)),?_⟩
  unfold realLabels markLaw shortcutUniformProduct
  rw [Measure.infinitePi_map_pi _ (fun _=>measurable_subtype_coe)]
  simp only [unitInterval.measurePreserving_coe.map_eq,shortcutUniformLaw]

theorem realLabels_threshold (p : Bias) (m : Marks) : shortcutThresholdConfig p (realLabels m) = configuration p m := by
  funext z
  change (if (m z).val ≤ p.val then true else false) = decide (m z ≤ p)
  by_cases h : (m z).val ≤ p.val
  · rw [ite_eq_left h]; exact (decide_eq_true (show m z ≤ p from h)).symm
  · rw [ite_eq_right h]; exact (decide_eq_false (show ¬m z ≤ p from h)).symm

local instance nativeLabelsSecondCountable : SecondCountableTopology State :=
  (GPSQuad.quad_state_compact_metric (X:=GPSPlane.Plane)).2.2

theorem label_pair_exact (R : ℝ) (rp : 0 < R) (p q : Bias) :
    ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure (Site → ℝ))
      (fun u=>(encode R rp (shortcutThresholdConfig p u),encode R rp (shortcutThresholdConfig q u))) =
        pairOfStates R rp p q := by
  apply Subtype.ext
  let f := fun u : Site → ℝ => (encode R rp (shortcutThresholdConfig p u), encode R rp (shortcutThresholdConfig q u))
  have mf : Measurable f := ((continuous_encode R rp).measurable.comp (measurePreserving_shortcutThresholdConfig p).measurable).prodMk
    ((continuous_encode R rp).measurable.comp (measurePreserving_shortcutThresholdConfig q).measurable)
  change shortcutUniformProduct.map f = (markLaw.map (setPair p q)).map (encodeTwo R rp)
  rw [←measurePreserving_realLabels.map_eq,Measure.map_map mf measurePreserving_realLabels.measurable,
    Measure.map_map (continuous_encodeTwo R rp).measurable (measurable_setPair p q)]
  apply congrArg (fun g : Marks → State × State => markLaw.map g)
  funext m
  exact Prod.ext (congrArg (encode R rp) (realLabels_threshold p m)) (congrArg (encode R rp) (realLabels_threshold q m))
#print axioms measurePreserving_realLabels
#print axioms label_pair_exact
end KiwiLean.R404.Triangular.DiskThreshold
