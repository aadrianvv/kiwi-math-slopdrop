import KiwiLean.R033.ConditionalStreamLaw
/-! The true joint conditional law of arbitrarily many left- and moving
right-end observations, not a product of the conditional marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
def conditionalObservations {Y X ι:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsFiniteMeasure W](u:Y→ι→X)(A:Set Y)(pos:W A≠0):ProbabilityMeasure (ι→X):=
  letI :IsProbabilityMeasure (ProbabilityTheory.cond W A):=cond_isProbabilityMeasure pos
  (ProbabilityTheory.cond W A).toProbabilityMeasure.map u

theorem conditional_observation_mass {Y X ι:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsFiniteMeasure W](u:Y→ι→X)(mu:Measurable u)(A:Set Y)(pos:W A≠0)
    (i:ι)(B:Set X)(mb:MeasurableSet B):
    ((conditionalObservations W u A pos:Measure (ι→X)).real ((fun z:ι→X=>z i) ⁻¹' B))=
       W.real (A∩(fun y=>u y i) ⁻¹' B)/W.real A:=by
  have mv:MeasurableSet ((fun z:ι→X=>z i) ⁻¹' B):=measurable_pi_apply i mb
  have my:=mu mv
  change (((ProbabilityTheory.cond W A).map u) _).toReal=_
  rw [Measure.map_apply mu mv,cond_apply' my W]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..
#print axioms conditional_observation_mass
end KiwiLean.R033
