import KiwiLean.R404.Dec23CriticalDyadicBand
import KiwiLean.R404.Dec23CriticalTailDerivatives
/-! A single unmarked, untilted volume-band normalization determines all
critical lattice coefficients. It is an actual Bernoulli event with a finite
cluster, not a local probability or an assumed smooth density. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Real KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_lattice_differences_of_one_band {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (band:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)) atTop
      (𝓝 ((1-(2:ℝ)^(-(5/91:ℝ)))*cV))) (j:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91+(j:ℝ))*diff j (fullVolumeMass critical) n)
      atTop (𝓝 (criticalDifferenceCoefficient cV j)):=
  critical_all_differences_of_tail_amplitude hc disk ((critical_tail_amplitude_iff_one_band hc disk).mpr band) j

#print axioms finite_tail_dyadic_band
#print axioms critical_tail_amplitude_iff_one_band
#print axioms critical_lattice_differences_of_one_band
end KiwiLean.R404.Triangular.RecordCross
end
