import KiwiLean.R404.Dec24ShapeClusterMassSupport
import KiwiLean.R404.Dec24ShapeCompactTestSeparation
import KiwiLean.R404.Dec24ShapeFiniteCylinderMoments
import KiwiLean.R404.Dec24ShapeTightCylinderDetermination
import KiwiLean.R404.Dec24GPSFiniteAreaMetric

/-! K1613, §3: exact bounded-mass tight spatial laws are uniquely
determined by the mixed products of compactly supported nonnegative
test integrals. Finite-cylinder determination and the compact
approximation step are both explicit. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeOuterLaws_determined_by_products {C : ℝ≥0} {u : ℕ→ℝ≥0}
    (hu : Tendsto u atTop (𝓝 0))
    {μ ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    (hμ : μ∈shapeOuterCompact C u) (hν : ν∈shapeOuterCompact C u)
    (mom : ∀ (n : ℕ) (a : Fin n→ShapeCompactTest),
      (∫ x, ∏ i, shapeEval (a i) x ∂(μ:Measure (FiniteMeasure (ℝ×ℝ))))=
      (∫ x, ∏ i, shapeEval (a i) x ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))))) : μ=ν := by
  have capμ : ∀ᵐ x ∂(μ:Measure (FiniteMeasure (ℝ×ℝ))), x.mass≤C :=
    (outerCompact_ae_compact_support hu hμ).mono fun x hx => by obtain ⟨k,hk⟩ := hx; exact hk.1
  have capν : ∀ᵐ x ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), x.mass≤C :=
    (outerCompact_ae_compact_support hu hν).mono fun x hx => by obtain ⟨k,hk⟩ := hx; exact hk.1
  have bd (φ : ShapeCompactTest) : ∃ M≥0,
      (∀ᵐ x ∂(μ:Measure (FiniteMeasure (ℝ×ℝ))), |shapeEval φ x|≤M) ∧
      (∀ᵐ x ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), |shapeEval φ x|≤M) := by
    obtain ⟨M,hM,H⟩ := shapeEval_bound_on_mass φ C
    exact ⟨M,hM,capμ.mono H,capν.mono H⟩
  have tight : ∀ δ>0, ∃ K : Set (FiniteMeasure (ℝ×ℝ)), IsCompact K ∧
      (μ:Measure (FiniteMeasure (ℝ×ℝ))).real Kᶜ≤δ ∧ (ν:Measure (FiniteMeasure (ℝ×ℝ))).real Kᶜ≤δ := by
    intro δ hδ
    have H := (NNReal.continuous_coe.tendsto 0).comp hu
    have H' : Tendsto (fun k => (u k:ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun k => (u k:ℝ)) atTop (𝓝 ((0:ℝ≥0):ℝ)) at H
      simpa only [NNReal.coe_zero] using H
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp H' δ hδ)
    have hb : (u k:ℝ)≤δ := by
      have Hk := hk k le_rfl
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at Hk
      exact Hk.le
    refine ⟨shapeCompact C k,isCompact_shapeCompact C k,?_⟩
    constructor
    · have h := NNReal.coe_le_coe.mpr (hμ k)
      exact h.trans hb
    · have h := NNReal.coe_le_coe.mpr (hν k)
      exact h.trans hb
  have cyl := Shape.finite_cylinder_expectations_of_products (fun φ μ => shapeEval φ μ)
    (fun φ => (shapeEval φ).continuous.measurable) (μ:Measure (FiniteMeasure (ℝ×ℝ)))
    (ν:Measure (FiniteMeasure (ℝ×ℝ))) bd mom
  have H := Shape.tight_cylinders_determine_expectations shapeEval shapeEval_separates
    (μ:Measure (FiniteMeasure (ℝ×ℝ))) (ν:Measure (FiniteMeasure (ℝ×ℝ))) tight cyl
  let : IsFiniteMeasure (μ:Measure (FiniteMeasure (ℝ×ℝ))) := inferInstance
  let : IsFiniteMeasure (ν:Measure (FiniteMeasure (ℝ×ℝ))) := inferInstance
  let : MetrizableSpace (FiniteMeasure (ℝ×ℝ)) := UnmarkedArea.finite_area_compatible_metric
  have he : (μ:Measure (FiniteMeasure (ℝ×ℝ)))=(ν:Measure (FiniteMeasure (ℝ×ℝ))) :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure (μ:=(μ:Measure (FiniteMeasure (ℝ×ℝ))))
      (ν:=(ν:Measure (FiniteMeasure (ℝ×ℝ)))) H
  exact Subtype.ext he

#print axioms shapeOuterLaws_determined_by_products
end KiwiLean.R404.Triangular
end
