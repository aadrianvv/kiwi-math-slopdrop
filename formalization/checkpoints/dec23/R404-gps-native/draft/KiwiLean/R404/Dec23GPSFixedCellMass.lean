import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A weakly convergent *unnormalized* unmarked pivotal measure evaluates
correctly on a fixed grid cell at every regular boundary, independently of
whether the total mass in the limit is positive. Probability normalization
is only used away from zero. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace KiwiLean.R404.GPSRead
variable {Z J:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

theorem finite_cell_mass {l:Filter J} {M:J→FiniteMeasure Z} {m:FiniteMeasure Z}
    (weak:Tendsto M l (𝓝 m)) (E:Set Z) (regular:(m:Measure Z) (frontier E)=0):
    Tendsto (fun n=>(M n:Measure Z).real E) l (𝓝 ((m:Measure Z).real E)):=by
  change Tendsto (fun n=>((M n E:ℝ≥0):ℝ)) l (𝓝 ((m E:ℝ≥0):ℝ))
  apply NNReal.continuous_coe.continuousAt.tendsto.comp
  by_cases z:m=0
  · subst m
    have H:Tendsto (fun n=>(M n).mass) l (𝓝 0):=by simpa only [FiniteMeasure.mass_zero] using weak.mass
    simp only [FiniteMeasure.zero_apply]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>zero_le _) (fun n=>(M n).apply_le_mass E)
  · have nz:(m.normalize:Measure Z) (frontier E)=0:=by
      rw [m.toMeasure_normalize_eq_of_nonzero z,Measure.smul_apply,regular,smul_zero]
    have hn:m.normalize (frontier E)=0:=by
      change ((m.normalize:Measure Z) (frontier E)).toNNReal=0
      rw [nz,ENNReal.zero_toNNReal]
    have lim:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (FiniteMeasure.tendsto_normalize_of_tendsto weak z) hn
    have H:=weak.mass.mul lim
    simpa only [←FiniteMeasure.self_eq_mass_mul_normalize] using H

#print axioms finite_cell_mass
end KiwiLean.R404.GPSRead
