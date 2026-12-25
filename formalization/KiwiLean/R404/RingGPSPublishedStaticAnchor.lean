import KiwiLean.R404.RingGPSStaticSlice
import KiwiLean.R404.RingDGLZGPSNegativeBias
/-! # One printed near-critical snapshot and one fixed unmarked pivotal measure
give the negative anchor of the actual native whole-plane state. The clock uses
the original true Cartesian square. The circle prefactor is not substituted
for the square one. The explicit metrizability and probability assumptions
remain literature inputs, not new axioms nor native closures of those inputs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory TopologicalSpace GPSPlane PivotalTest
open scoped ENNReal Topology
theorem one_native_anchor_from_printed [MetrizableSpace SepBound] {D:ℝ→Set Site} {B d:ℝ}
    (rim:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R B) (dp:0<d)
    (disk:Clock.Sharp (fun r=>Clock.annularWeight (D r)) d) (gps:FixedAnnularGPS)
    {u:ProbabilityMeasure SepBound}
    (slice:Tendsto (fixedPlaneOriginal fixedSquareBias) atTop (𝓝 u)):
    ∃ (v:ProbabilityMeasure State) (a:ℝ),0<a ∧ Tendsto (natBiasLaw fixedSquareBias) atTop (𝓝 v) ∧
       Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=by
  obtain ⟨a,pos,raw⟩:=negative_bias_from_printed_critical rim dp disk gps
  obtain ⟨v,hv⟩:=native_of_gps_static_slice fixedSquareBias slice
  exact ⟨v,a,pos,hv,raw⟩
#print axioms one_native_anchor_from_printed
end KiwiLean.R404.Triangular.DiskThreshold

