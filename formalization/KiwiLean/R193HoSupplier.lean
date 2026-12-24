import KiwiLean.R193MidpointInterop
import KiwiLean.R193SlicingUpper
import KiwiLean.ThirdParty.HoBrunnMinkowski.BrunnMinkowski

/-!
# R193 upper bound with the checked Brunn–Minkowski supplier

The covered supplier is Jonathan Ho's coordinate Brunn–Minkowski theorem
under the notice in `ThirdParty/HoBrunnMinkowski`. The reverse
volume-product bound remains an explicit input.
-/

set_option autoImplicit false

open MeasureTheory

namespace KiwiLean.R193HoSupplier

open R193UpperCollision (Space)
open R193ProductEndpoint (ReverseVolumeProductBound)
open R193LatticeNormalization (LatticeSpannedIn)
open R193ArbitraryModerate (latticeVolumeScale)
open R193MidpointInterop (CoordinateBrunnMinkowski uniformMidpointDifference_of_coordinate)
open R193VolumeChain (UniformMidpointDifference)

theorem coordinateBrunnMinkowski : CoordinateBrunnMinkowski :=
  @KiwiLean.ThirdParty.HoBrunnMinkowski.brunn_minkowski

theorem midpointDifference (n : ℕ) : UniformMidpointDifference n :=
  uniformMidpointDifference_of_coordinate coordinateBrunnMinkowski n

/-- Only the external reverse volume-product estimate remains. The
Brunn–Minkowski input is supplied by a checked Lean theorem. -/
theorem lattice_slice_of_reverse_volume {n : ℕ} (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Space n)) (hn : 2 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤)
    (reverse : ReverseVolumeProductBound K)
    (j : ℕ) (positiveCodimension : 1 ≤ j) (proper : j < n) :
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * latticeVolumeScale L K))^j *
        ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ) :=
  R193SlicingUpper.lattice_slice_of_reverse_volume_and_midpoint_difference
    L K hn compact convex origin symmetric spanning reverse (midpointDifference n)
    j positiveCodimension proper

end KiwiLean.R193HoSupplier
