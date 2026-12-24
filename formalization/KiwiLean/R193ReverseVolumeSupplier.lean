import KiwiLean.R193OAIEmbeddingHandoff
import KiwiLean.R193HoSupplier
import OAI.Geometry.PolarProducts.PolarApproximation

/-!
# R193 with both geometric ingredients supplied

The reverse-volume bound uses the capacity-π embedding given by
OpenAI's `symmetric_polar_embedding` on the actual Euclidean body.
Brunn–Minkowski is supplied independently by the existing Ho link.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace KiwiLean.R193ReverseVolumeSupplier

open R193UpperCollision (Space)
open R193ProductEndpoint (ReverseVolumeProductBound)
open R193LatticeNormalization (LatticeSpannedIn)
open R193ArbitraryModerate (latticeVolumeScale)

theorem reverse_volume_product {n : ℕ} (K : Set (Space n)) (hn : 1 ≤ n)
    (compact : IsCompact K) (convex : Convex ℝ K) (origin : (0 : Space n) ∈ interior K)
    (symmetric : ∀ x ∈ K, -x ∈ K) : ReverseVolumeProductBound K :=
  R193OAIEmbeddingHandoff.reverseVolume_from_OAI_embedding K hn compact convex origin symmetric
    (@OAI.SymmetricPolar.symmetric_polar_embedding)

/-- The all-volume R193 upper bound, with no remaining
reverse-volume or midpoint-difference premise. -/
theorem lattice_slice {n : ℕ} (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Space n)) (hn : 2 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤)
    (j : ℕ) (positiveCodimension : 1 ≤ j) (proper : j < n) :
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * latticeVolumeScale L K))^j *
        ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ) :=
  R193HoSupplier.lattice_slice_of_reverse_volume L K hn compact convex origin symmetric spanning
    (reverse_volume_product K (by omega) compact convex origin symmetric)
    j positiveCodimension proper

end KiwiLean.R193ReverseVolumeSupplier
