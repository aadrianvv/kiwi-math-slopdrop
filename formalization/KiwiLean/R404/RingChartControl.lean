import KiwiLean.R404.RingChartMap
import KiwiLean.R404.RingRoomRadii
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Source-faithful normalized charts as bounded functions in fixed rooms -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped NNReal BoundedContinuousFunction

theorem room_map_lipschitz {V : Set Site} (D : DiskMap V) {r : ℝ} (hr : r<1) :
    LipschitzWith (chartLip hr) (roomMap D hr) := by
  have rq := lt_mid hr
  have q1 := mid_lt_one hr
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (normalizedMap D x) (normalizedMap D y) ≤ (2*coreBound (mid r)/(mid r-r))*dist (x:ℂ) y
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr rq)]
  exact normalized_upper D rq q1 (mem_closedBall_zero_iff.mp y.2) (mem_closedBall_zero_iff.mp x.2)

theorem room_inverse {V : Set Site} (D : DiskMap V) {r : ℝ} (hr : r<1)
    (x y : ℂ) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    dist x y ≤ (2/coreDepth r)*dist (normalizedMap D x) (normalizedMap D y) := by
  have dp := depth_pos hr
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  exact normalized_lower D hr hy hx

#print axioms normalized_deriv_zero
#print axioms room_map_lipschitz
#print axioms room_inverse
end KiwiLean.R404.RingTransfer
