import KiwiLean.S0003.ClusterCapacity

/-! Microscopic union in an orthonormal chart, with the origin
included and radius corrected by the fixed shrinkage parameter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open Polar

def offsetUnion {d : ℕ} (A : Chart d) (Y : Finset (Coord d)) (u ζ r : ℝ) : Set (Space d) :=
  ⋃ y ∈ cluster Y, Metric.closedBall ((r/u) • embed (A y)) (r*(1-ζ/u))

end Newton
end KiwiLean.S0003
