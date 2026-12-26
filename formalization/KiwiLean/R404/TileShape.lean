import KiwiLean.R404.RingRoughMeanShape
import KiwiLean.R404.TileCharts

/-! The shape companion from averaged critical segment
crossings alone. The charts are supplied by the lattice-domain theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock RectangleCrossing
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
open KiwiLean.R398.Arm.Transform.Stop.Peel GPSPlane.Cutoff.Moment

theorem shape_companion_of_averaged_crossings (read : AveragePrices) :
    ∃ Q : ShapeParameter → ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q :=
  shape_companion_of_average_prices TileDomain.Mapping.domain_charts read

#print axioms shape_companion_of_averaged_crossings
end KiwiLean.R404.Triangular.Shape
end
