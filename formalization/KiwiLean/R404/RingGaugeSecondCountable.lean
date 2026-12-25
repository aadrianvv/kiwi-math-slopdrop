import KiwiLean.R404.Dec24GPSGaugeQuotient
import KiwiLean.R404.Dec24BoundaryScaleTests
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
/-! The *actual* boundary-only, all-corner-reparametrization distance on
unparametrized GPS quadrilateral tests has a countable base. No assertion
that this distance bounds the uniform norm of the interior embedding. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Filter Topology TopologicalSpace GPSQuad
variable {X:Type*} [MetricSpace X]
theorem gauge_self (F:BoundaryTest X):gauge F F=0:=by
 apply le_antisymm _ (gauge_nonneg F F)
 by_contra! h
 exact (lt_irrefl _) ((within_iff_gauge_lt _ _ _).mp (within_refl F h))
theorem gauge_comm (F G:BoundaryTest X):gauge F G=gauge G F:=by
 apply le_antisymm <;> by_contra! h
 · exact (lt_irrefl _) ((within_iff_gauge_lt _ _ _).mp (within_symm ((within_iff_gauge_lt _ _ _).mpr h)))
 · exact (lt_irrefl _) ((within_iff_gauge_lt _ _ _).mp (within_symm ((within_iff_gauge_lt _ _ _).mpr h)))
theorem gauge_tri (F G H:BoundaryTest X):gauge F H≤gauge F G+gauge G H:=by
 by_contra! h
 let d:ℝ:=(gauge F H-(gauge F G+gauge G H))/3
 have dp:0<d:=by dsimp only [d];linarith
 have fg:= (within_iff_gauge_lt F G _).mpr (lt_add_of_pos_right (gauge F G) dp)
 have gh:= (within_iff_gauge_lt G H _).mpr (lt_add_of_pos_right (gauge G H) dp)
 have p:=(within_iff_gauge_lt F H _).mp (within_comp fg gh)
 dsimp only [d] at p
 linarith
@[instance_reducible] def actualGaugePseudoMetric : PseudoMetricSpace (BoundaryTest X) :=
 PseudoMetricSpace.ofDistTopology gauge gauge_self gauge_comm gauge_tri isOpen_iff_GPS_gauge
theorem gauge_second_countable [SecondCountableTopology X]:SecondCountableTopology (BoundaryTest X):=by
 let _:PseudoMetricSpace (BoundaryTest X):=actualGaugePseudoMetric
 have ct:Continuous (BoundaryTest.mk:EmbeddedTest X→BoundaryTest X):=by
   apply continuous_boundary_of_joint_evaluation
   exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
 have sur:Function.Surjective (BoundaryTest.mk:EmbeddedTest X→BoundaryTest X):=fun ⟨f⟩=>⟨f,rfl⟩
 let _:SeparableSpace (BoundaryTest X):=sur.denseRange.separableSpace ct
 exact UniformSpace.secondCountable_of_separable _
#print axioms actualGaugePseudoMetric
#print axioms gauge_second_countable
end KiwiLean.R404.GPSBoundary
