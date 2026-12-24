import KiwiLean.R404.Dec24ShapePairEvalContinuous
import KiwiLean.R404.Dec24ShapeEmpiricalLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fin.VecNotation
/-! Compute the joint test on two samples of the *same* finite empirical
cluster measure. The diagonal sites are included. Neither independent
clusters nor a product test are used. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory Filter Function Finset
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
abbrev ShapeXY:=ℝ×ℝ

theorem area_finite_eval_real (R:ℝ) (a:ℝ≥0) (C:Finset Site) (h:ShapeXY→ℝ) (_hm:Measurable h) :
    (∫x,h x ∂(RecordCross.areaClusterMeasure R a C:Measure ShapeXY))=(a:ℝ)*∑x∈C,h (RecordCross.areaPoint R x):=by
  rw [RecordCross.areaClusterMeasure,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum]
  change (∫x,h x ∂((a:ℝ≥0∞) • (∑ z∈C,Measure.dirac (RecordCross.areaPoint R z))))=_
  rw [integral_smul_measure]
  change ((a:ℝ≥0∞).toReal)*(∫ x,h x ∂(∑ z∈C,Measure.dirac (RecordCross.areaPoint R z)))=_
  rw [ENNReal.coe_toReal,integral_finsetSum_measure (fun z _=>integrable_dirac (by finiteness))]
  simp only [integral_dirac]

theorem area_finite_pair_eval (R:ℝ) (a:ℝ≥0) (C:Finset Site) (h:(ShapeXY×ShapeXY)→ᵇℝ) :
    KiwiLean.R404.Shape.pairEval h (RecordCross.areaClusterMeasure R a C)=
      (a:ℝ)^2*∑x∈C,∑y∈C,h (RecordCross.areaPoint R x,RecordCross.areaPoint R y):=by
  let μ:Measure ShapeXY:=RecordCross.areaClusterMeasure R a C
  have int : Integrable h (μ.prod μ):=Integrable.of_bound h.continuous.measurable.aestronglyMeasurable ‖h‖
    (Eventually.of_forall fun x=>h.norm_coe_le_norm x)
  rw [KiwiLean.R404.Shape.pairEval,integral_prod (f:=fun z=>h z) _]
  · have inner (x:ShapeXY): (∫y,h (x,y) ∂μ)=(a:ℝ)*∑y∈C,h (x,RecordCross.areaPoint R y):=
      area_finite_eval_real R a C _ (h.continuous.measurable.comp (measurable_const.prodMk measurable_id))
    change (∫ x,(∫ y,h (x,y) ∂μ) ∂μ)=_
    simp_rw [inner]
    have outer:Measurable (fun x:ShapeXY=>(a:ℝ)*∑y∈C,h (x,RecordCross.areaPoint R y)):=
      measurable_const.mul (Finset.measurable_fun_sum _ (fun y _=>h.continuous.measurable.comp (measurable_id.prodMk measurable_const)))
    rw [show μ=(RecordCross.areaClusterMeasure R a C:Measure ShapeXY) from rfl,area_finite_eval_real R a C _ outer]
    rw [←Finset.mul_sum];ring
  · exact int

theorem shape_two_tuple_sum {α:Type*} [DecidableEq α] (B:Finset α) (h:α→α→ℝ) :
    (∑x∈Fintype.piFinset (fun _ : Fin 2=>B),h (x 0) (x 1)) = ∑x∈B,∑y∈B,h x y:=by
  rw [←Finset.sum_product']
  apply Finset.sum_bij (fun x _=>(x 0,x 1))
  · intro x hx; exact Finset.mem_product.mpr ⟨(Fintype.mem_piFinset.mp hx) 0,(Fintype.mem_piFinset.mp hx) 1⟩
  · intro x _ y _ ee; apply (finTwoArrowEquiv α).injective; exact ee
  · intro z hz
    refine ⟨![z.1,z.2],Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i; fin_cases i <;> first | exact (Finset.mem_product.mp hz).1 | exact (Finset.mem_product.mp hz).2
    · exact Prod.eta z
  · intro _ _;rfl

#print axioms area_finite_pair_eval
#print axioms shape_two_tuple_sum
end KiwiLean.R404.Triangular
end
