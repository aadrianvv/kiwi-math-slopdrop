import KiwiLean.R412.SpreadScales

/-!
# R412: an integral schedule for the graph search

Use the natural numbers that witness the analytical threshold
bounds without any ceiling errors. The choice of spread level
runs from zero to the fixed upper bound on the topology.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Spread

def growth (h : ℕ) := 10^50 * (h+1)^50
def directions (h : ℕ) := 1000*(h+1)^4
def extent (h : ℕ) := 10^9 * (directions h+1)^4
def distanceUnit (h i n : ℕ) := 10^6 * h^2 * (growth h ^ i * n)
def searchRadius (h i n : ℕ) := 2000 * extent h * distanceUnit h i n

theorem growth_eq (h : ℕ) : (growth h : ℝ) = radix h := by
  simp only [growth,radix,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]

theorem extent_eq (h : ℕ) : (extent h : ℝ) = locality h := by
  simp only [extent,directions,locality,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,Nat.cast_ofNat]

theorem distanceUnit_eq (h i n : ℕ) :
    (distanceUnit h i n:ℝ) = unit h (radix h ^ i * n) := by
  simp only [distanceUnit,unit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,growth_eq]

theorem searchRadius_eq (h i n : ℕ) :
    (searchRadius h i n:ℝ) = 2000 * locality h * unit h (radix h ^ i * n) := by
  simp only [searchRadius,Nat.cast_mul,Nat.cast_ofNat,extent_eq,distanceUnit_eq]

theorem unit_upper {h i : ℕ} (hi : i ≤ h) (n : ℕ) :
    distanceUnit h i n ≤ distanceUnit h h 1 * n := by
  have hh : 1 ≤ growth h := by
    unfold growth
    exact Nat.succ_le_of_lt (by positivity)
  rw [distanceUnit,distanceUnit,mul_one,mul_assoc _ (growth h ^ h) n]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow_le_pow_right₀ hh hi))

end Spread
end KiwiLean.R412.Routing
