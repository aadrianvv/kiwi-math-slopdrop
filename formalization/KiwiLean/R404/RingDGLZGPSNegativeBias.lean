import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
import KiwiLean.R404.Dec24DiskBoundaryCoasts
import KiwiLean.R404.RingGPSFixedSquareBias
/-! The two critical printed inputs alone yield the negative GPS raw bias
constant. The annular geometry is only the ordinary discrete loop approximating
a circle with bounded lattice error, not an equality of two four-arm probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory PivotalTest
open scoped ENNReal Topology
theorem negative_bias_from_printed_critical {D:ℝ→Set Site} {B d:ℝ}
    (rim:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R B) (dp:0<d)
    (disk:Clock.Sharp (fun r=>Clock.annularWeight (D r)) d) (gps:FixedAnnularGPS):
    ∃ a:ℝ,0<a ∧ Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=by
  obtain ⟨c,cp,amp⟩:=square_amplitude_from_raw_gps ((Clock.disk_domains_of_boundary_circles rim).input dp disk) gps
  exact ⟨1/(2*c),one_div_pos.mpr (mul_pos (by norm_num) cp),actual_gps_negative_raw cp amp⟩
#print axioms negative_bias_from_printed_critical
end KiwiLean.R404.Triangular.DiskThreshold

