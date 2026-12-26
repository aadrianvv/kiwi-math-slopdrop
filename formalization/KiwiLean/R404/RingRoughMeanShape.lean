import KiwiLean.R404.RingRoughMeanLaws
import KiwiLean.R404.ShapeFromCriticalArms

/-! The shape companion from finite-domain charts and averaged
critical segment crossings. Both hypotheses concern only critical data. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock RectangleCrossing
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
open KiwiLean.R398.Arm.Transform.Stop.Peel GPSPlane.Cutoff.Moment

theorem shape_companion_of_average_prices (charts : DomainCharts) (read : AveragePrices) :
    ∃ Q : ShapeParameter → ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q := by
  obtain ⟨e,ep,eh,input⟩ := shape_companion_from_critical_arms
  obtain ⟨c,d,η,cp,dp,hp,order,disk,prices,gate,_⟩ := arm_inputs charts
  exact input ep le_rfl cp dp order hp disk prices (gate e ep eh)
    (all_laws_of_average_prices charts read)

#print axioms shape_companion_of_average_prices
end KiwiLean.R404.Triangular.Shape
end
