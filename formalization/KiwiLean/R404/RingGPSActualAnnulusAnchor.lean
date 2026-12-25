import KiwiLean.R404.RingGPSPublishedStaticAnchor
import KiwiLean.R404.RingCanonicalDiskRim
/-! The fixed λ=-1 raw GPS weak snapshot, together with the two specified
critical printed inputs, on an explicit sequence of nested TRUE lattice domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory TopologicalSpace GPSPlane PivotalTest
open scoped Topology
theorem one_native_anchor_from_actual_annulus [MetrizableSpace SepBound] {d:ℝ}
    (dp:0<d) (disk:Clock.Sharp (fun r=>Clock.annularWeight (Clock.roundedDisk r)) d)
    (gps:FixedAnnularGPS) {u:ProbabilityMeasure SepBound}
    (slice:Tendsto (fixedPlaneOriginal fixedSquareBias) atTop (𝓝 u)):
    ∃ (v:ProbabilityMeasure State) (a:ℝ),0<a ∧ Tendsto (natBiasLaw fixedSquareBias) atTop (𝓝 v) ∧
       Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=
  one_native_anchor_from_printed Clock.roundedDisk_eventual_circle dp disk gps slice
#print axioms one_native_anchor_from_actual_annulus
end KiwiLean.R404.Triangular.DiskThreshold

