import KiwiLean.R007.ExactRealizedCentralRecord
import KiwiLean.R007.ExactLowTripleCoordinatesBounds
/-! All eight incoming coordinates are bounded on genuine low arrays.
This is purely deterministic and does not import any disintegration or CLT. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology
theorem true_quarter_observation_box {n:ℕ}(big:32≤temperature n){R:ℝ}(rn:0≤R)(X:QuarterInput n)
    (d:|X.obs.1|≤1)(e:|X.obs.2.1|≤1)
    (zp:0≤cutTolerance X.lp (contrastRow (X.x.1,X.y.1)))
    (ax:|centeredWingMark _ (temperature_pos n) X.x.1|≤R)
    (ay:|centeredWingMark _ (temperature_pos n) X.y.1|≤R)
    (wp:0≤cutTolerance X.lp (contrastRow (X.y.2,X.x.2)))
    (byy:|centeredWingMark _ (temperature_pos n) X.y.2|≤R)
    (bx:|centeredWingMark _ (temperature_pos n) X.x.2|≤R):
    X.obs∈arrivalBox (16*R):=by
  have H: temperature n/4<(quarterSide (temperature n):ℝ)+1:=Nat.lt_floor_add_one _
  have full:temperature n/8≤(quarterSide (temperature n):ℝ):=by linarith only[H,big]
  exact ⟨abs_le.mp d,abs_le.mp e,
    realized_triple_bounds (temperature_pos n) rn X.lp full (X.x.1,X.y.1) zp ax ay,
    realized_triple_bounds (temperature_pos n) rn X.lp full (X.y.2,X.x.2) wp byy bx⟩
#print axioms true_quarter_observation_box
end KiwiLean.R007.BlockFourier.MacroBridge
