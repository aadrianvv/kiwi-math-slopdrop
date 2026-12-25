import KiwiLean.R404.RingLocalGPSLimit
import KiwiLean.R404.RingDGLZGPSNegativeBias
import KiwiLean.R404.RingCanonicalDiskRim
/-! Single negative snapshot at the TRUE microscopic GPS bias. The
near-critical source uses only bounded disks and (9.2) at λ=-1,
not Theorem 9.8, joint probabilities or any a.s. path theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Filter MeasureTheory TopologicalSpace GPSPlane PivotalTest
open scoped Topology
theorem one_native_anchor_from_bounded_slices {d:ℝ}
    (dp:0<d)(disk:Clock.Sharp (fun r=>Clock.annularWeight (Clock.roundedDisk r)) d)
    (gps:FixedAnnularGPS)(slice:GPSRoom.LocalSlices fixedSquareBias):
    ∃(v:ProbabilityMeasure GPSPlane.State)(a:ℝ),0<a ∧ Tendsto (natBiasLaw fixedSquareBias) atTop (𝓝 v) ∧
    Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=by
 obtain ⟨v,hv⟩:=GPSRoom.native_law_from_local_slices _ slice
 obtain ⟨a,ap,ha⟩:=negative_bias_from_printed_critical Clock.roundedDisk_eventual_circle dp disk gps
 exact ⟨v,a,ap,hv,ha⟩
#print axioms one_native_anchor_from_bounded_slices
end KiwiLean.R404.Triangular.DiskThreshold
