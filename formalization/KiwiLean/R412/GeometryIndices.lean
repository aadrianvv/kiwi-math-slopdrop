import KiwiLean.R412.TileSchedule
import KiwiLean.R412.PolylogSource
import KiwiLean.R412.StretchIntegral
import KiwiLean.R412.UsedHostNumbering

/-!
# R412: the approximation constant depends only on the host budget

Absorb the number of short and long directions, the halo scale,
the tree-list allowance and the maximum distortion unit into
one constant. The exponent is 31, independent of the host.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace KiwiLean.R412.Routing.Spread
open Perturbation

def capacity (h : ℕ) := h + directions h + extent h + 221188 + distanceUnit h h 1
def price (h : ℕ) := 2 * Polylog.factor (capacity h) 3 * (distanceUnit h h 1:ℝ)

theorem capacity_spec (h : ℕ) :
    h ≤ capacity h ∧ directions h ≤ capacity h ∧ extent h ≤ capacity h ∧
      221188 ≤ capacity h ∧ distanceUnit h h 1 ≤ capacity h := by
  unfold capacity
  omega

theorem allowance_le (h m : ℕ) :
    Stretch.allowance 55296 3 m ≤ capacity h * levels m^3 :=
  Nat.mul_le_mul_right _ (capacity_spec h).2.2.2.1

theorem size_bound {h i m n : ℕ} (hi : i ≤ h) (hn : n ≤ 4*m) :
    distanceUnit h i n ≤ 4*(capacity h+1)*m := by
  calc
    _ ≤ distanceUnit h h 1 * n := unit_upper hi _
    _ ≤ (capacity h+1) * (4*m) := Nat.mul_le_mul
      ((capacity_spec h).2.2.2.2.trans (Nat.le_succ _)) hn
    _ = _ := by ring

theorem price_pos {h : ℕ} (hh : 2 ≤ h) : 0 < price h := by
  have hp := Polylog.factor_pos (capacity h) 3
  have hu : 0 < h := by omega
  unfold price distanceUnit growth
  positivity

theorem price_le {h i n m : ℕ} (hi : i ≤ h) (hm : 2 ≤ m) :
    2 * Polylog.factor (capacity h) 3 * (distanceUnit h i n:ℝ) *
      Real.log (2*(m:ℝ))^(3+28) ≤ price h * n * Real.log (2*(m:ℝ))^31 := by
  have hp := Polylog.factor_pos (capacity h) 3
  have hu : (distanceUnit h i n:ℝ) ≤ (distanceUnit h h 1:ℝ) * n := by
    exact_mod_cast unit_upper hi n
  have hl : 0 ≤ Real.log (2*(m:ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*m from by omega))
  unfold price
  rw [mul_assoc (2 * Polylog.factor _ _) (distanceUnit h h 1:ℝ) n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (pow_nonneg hl _)

end KiwiLean.R412.Routing.Spread
end

#print axioms KiwiLean.R412.Routing.Spread.size_bound
#print axioms KiwiLean.R412.Routing.Spread.price_pos
#print axioms KiwiLean.R412.Routing.Spread.price_le
#print axioms KiwiLean.R412.Routing.Diagram.Whole.number
#print axioms KiwiLean.R412.Routing.Diagram.Intrinsic.number
