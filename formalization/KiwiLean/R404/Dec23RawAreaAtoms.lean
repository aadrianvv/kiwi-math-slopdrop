import KiwiLean.R404.Dec23AreaPointChart
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
/-! The finite Dirac counting measure on the actual mesh and its mass. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology Classical BigOperators

def areaSingleSite (x:ℝ×ℝ) : FiniteMeasure (ℝ×ℝ):=⟨Measure.dirac x,inferInstance⟩

def areaClusterMeasure (R:ℝ) (a:ℝ≥0) (C:Finset Site):FiniteMeasure (ℝ×ℝ):=
  a • (∑v∈C,areaSingleSite (areaPoint R v))

theorem areaClusterMeasure_eval (R:ℝ) (a:ℝ≥0) (C:Finset Site) (φ:(ℝ×ℝ)→ᵇℝ≥0):
    (areaClusterMeasure R a C).testAgainstNN φ = a*(∑v∈C,φ (areaPoint R v)):=by
  simp only [areaClusterMeasure,FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  congr 1
  apply ENNReal.coe_inj.mp
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.toMeasure_sum,lintegral_finsetSum_measure]
  simp [areaSingleSite,lintegral_dirac]

theorem areaClusterMeasure_mass (R:ℝ) (a:ℝ≥0) (C:Finset Site):
    (areaClusterMeasure R a C).mass=a*(C.card:ℝ≥0):=by
  rw [←FiniteMeasure.testAgainstNN_one,areaClusterMeasure_eval]
  simp

#print axioms areaClusterMeasure_eval
#print axioms areaClusterMeasure_mass
end KiwiLean.R404.Triangular.RecordCross
end
