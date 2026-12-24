import KiwiLean.R404.Dec24GPSExactRank16
import KiwiLean.R398.SharpOneArm

/-! Link the typed R404 bridge to R398's already released proof. Build
with the optional R398 target on LEAN_PATH, not the default library. -/
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Filter Real KiwiLean.R398
open scoped Topology

theorem absolute_original_gps_area :
    ∃ k : ℝ, 0 < k ∧ (∀ r : ℝ, 0 < r → 0 < gpsAreaBox r) ∧
      Tendsto (fun r : ℝ => r^oneArmExponent * gpsAreaBox r) atTop (𝓝 k) :=
  gps_area_of_exact_rank16_endpoint KiwiLean.R398.sharpOneArm

#print axioms absolute_original_gps_area
end KiwiLean.R404.Triangular.AreaAmplitude
