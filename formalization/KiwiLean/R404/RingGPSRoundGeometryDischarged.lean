import KiwiLean.R404.RingCanonicalDiskRim
import KiwiLean.R404.RingDGLZGPSNegativeBias
/-! The disk approximation convention is not an extra estimate: the only two
stochastic inputs to this scalar square-clock normalization are the two
critical literature results, on one explicit mesh disk family. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter PivotalTest
open scoped Topology
theorem negative_bias_from_gps_dglz {d:ℝ} (dp:0<d)
    (disk:Clock.Sharp (fun r=>Clock.annularWeight (Clock.roundedDisk r)) d)
    (gps:FixedAnnularGPS):
    ∃ a:ℝ,0<a ∧ Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=
  negative_bias_from_printed_critical Clock.roundedDisk_eventual_circle dp disk gps
#print axioms negative_bias_from_gps_dglz
end KiwiLean.R404.Triangular.DiskThreshold

