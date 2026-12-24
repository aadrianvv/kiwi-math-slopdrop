import KiwiLean.R404.Dec24ShapeWeakReadKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
/-! Genuine averaged, barycenter-centered profile as a probability law.
Sample the cluster's empirical measure, then a point from that same
measure, and subtract its own center, not the ensemble mean. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
def shapePointJoint (P:ProbabilityMeasure ShapeSpace):ProbabilityMeasure (ShapeSpace×(ℝ×ℝ)):=
  ⟨(P:Measure ShapeSpace)⊗ₘ unitRead,inferInstance⟩
def subtractCenter (x:ShapeSpace×(ℝ×ℝ)):ℝ×ℝ:=x.2-barycenter x.1
theorem measurable_subtractCenter:Measurable subtractCenter:=
  measurable_snd.sub (measurable_barycenter.comp measurable_fst)
def expectedCenteredProfile (P:ProbabilityMeasure ShapeSpace):ProbabilityMeasure (ℝ×ℝ):=
  (shapePointJoint P).map subtractCenter
def centeredTest (φ:BoundedContinuousFunction (ℝ×ℝ) ℝ)(μ:ShapeSpace):ℝ:=
  ∫x,φ (x-barycenter μ) ∂unitRead μ
theorem measurable_centeredTest (φ:BoundedContinuousFunction (ℝ×ℝ) ℝ):Measurable (centeredTest φ):=
  (StronglyMeasurable.integral_kernel_prod_right (κ:=unitRead) (f:=fun μ x=>φ (x-barycenter μ))
    (show StronglyMeasurable (φ ∘ subtractCenter) from (φ.continuous.measurable.comp measurable_subtractCenter).stronglyMeasurable)).measurable
theorem centeredTest_bound (φ:BoundedContinuousFunction (ℝ×ℝ) ℝ)(μ:ShapeSpace):‖centeredTest φ μ‖≤‖φ‖:=by
  have H:=norm_integral_le_of_norm_le_const (μ:=unitRead μ) (f:=fun x=>φ (x-barycenter μ)) (C:=‖φ‖)
    (Eventually.of_forall fun x=>φ.norm_coe_le_norm _)
  simpa only [centeredTest,probReal_univ,mul_one] using H
theorem expectedCenteredProfile_integral (P:ProbabilityMeasure ShapeSpace)(φ:BoundedContinuousFunction (ℝ×ℝ) ℝ):
    (∫x,φ x ∂(expectedCenteredProfile P:Measure (ℝ×ℝ)))=∫μ,centeredTest φ μ ∂(P:Measure ShapeSpace):=by
  unfold expectedCenteredProfile
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_subtractCenter.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  change (∫x,φ (subtractCenter x) ∂((P:Measure ShapeSpace)⊗ₘunitRead))=_
  apply Measure.integral_compProd
  exact Integrable.of_bound (φ.continuous.measurable.comp measurable_subtractCenter).aestronglyMeasurable ‖φ‖
    (Eventually.of_forall fun _=>φ.norm_coe_le_norm _)
#print axioms expectedCenteredProfile_integral
end KiwiLean.R404.Triangular.Shape
