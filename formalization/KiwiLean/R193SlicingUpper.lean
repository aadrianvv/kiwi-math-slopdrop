import KiwiLean.R193FinalSlicing
import KiwiLean.R193VolumeChain

/-!
# R193: arbitrary-lattice upper slicing bound

The same-section ledger in the all-volume assembly is supplied by the
actual shortest-normal volume chain, using its chosen Haar measure.
Only the named external reverse-volume theorem and the midpoint
difference instance of Brunn–Minkowski remain as inputs.
-/

set_option autoImplicit false

open MeasureTheory

namespace KiwiLean.R193SlicingUpper

open R193UpperCollision (Space LatticeSpanned)
open R193Minima (SpansWithLatticePoints)
open R193ProductEndpoint (ReverseVolumeProductBound)
open R193LatticeNormalization (LatticeSpannedIn normalizedBody normalized_body_conditions)
open R193ArbitraryModerate (latticeVolumeScale)
open R193FinalSlicing (RestrictionVolumeBound arbitrary_lattice_slice_of_volume_chain)
open R193VolumeChain (UniformMidpointDifference exists_restriction_volume_chain sectionNormalizedVolume)

variable {n : ℕ}

/-- Use the checked volume chain and its actual terminal section and
Haar measure, not a second abstract volume ledger. -/
theorem restrictionVolumeBound_of_midpointDifference (K : Set (Space n))
    (compact : IsCompact K) (convex : Convex ℝ K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (origin : (0 : Space n) ∈ interior K) (spanning : SpansWithLatticePoints K)
    (midpoint : UniformMidpointDifference n) (j : ℕ) (hj : j ≤ n) :
    RestrictionVolumeBound K j := by
  obtain ⟨H, state, ratio⟩ :=
    exists_restriction_volume_chain K compact convex symmetric origin spanning midpoint j hj
  refine ⟨H, state, (Measure.addHaar : Measure H), inferInstance, ?_⟩
  simpa only [sectionNormalizedVolume] using ratio

/-- The manuscript's upper bound in every codimension, for every
full-rank lattice. The two named external convex-geometric estimates
are explicit; no large-volume, moderate-volume, or product-case
condition is imposed on the input body. -/
theorem lattice_slice_of_reverse_volume_and_midpoint_difference (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Space n)) (hn : 2 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤)
    (reverse : ReverseVolumeProductBound K) (midpoint : UniformMidpointDifference n)
    (j : ℕ) (positiveCodimension : 1 ≤ j) (proper : j < n) :
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * latticeVolumeScale L K))^j *
        ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ) := by
  apply arbitrary_lattice_slice_of_volume_chain L K hn compact convex origin symmetric spanning
    reverse j positiveCodimension proper
  intro _ _ _
  obtain ⟨compact', convex', origin', symmetric', spanning'⟩ :=
    normalized_body_conditions L K compact convex origin symmetric spanning
  exact restrictionVolumeBound_of_midpointDifference (normalizedBody L K)
    compact' convex' symmetric' origin' spanning' midpoint j proper.le

#print axioms restrictionVolumeBound_of_midpointDifference
#print axioms lattice_slice_of_reverse_volume_and_midpoint_difference

end KiwiLean.R193SlicingUpper
