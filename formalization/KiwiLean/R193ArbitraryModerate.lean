import KiwiLean.R193LatticeNormalization
import KiwiLean.R193EasyProduct
import KiwiLean.R193PolarCovariance

/-!
# R193: moderate-volume slicing for an arbitrary full-rank lattice

Normalize the given lattice, apply the complete standard-grid
moderate-volume theorem, and pull its actual lattice section back.
The volume hypothesis and final factor use the original covolume.
Polar volume-product covariance lets us retain the external reverse-volume
bound in the original coordinates; there is no large-volume assertion here.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace KiwiLean.R193ArbitraryModerate

open R193UpperCollision (Space)
open R193LatticeNormalization (normalizedBody LatticeSpannedIn measureReal_normalizedBody
  normalized_body_conditions lattice_slice_of_normalized)
open R193ProductEndpoint (standardVolumeScale ReverseVolumeProductBound)
open R193EasyProduct (moderate_volume_standard_lattice_slice)
open R193PolarCovariance (reverseVolumeProduct_normalized_iff)

variable {n : ℕ}

/-- The manuscript's scale \(T=nv\) in the original coordinates,
where \(v=(\operatorname{vol}(K)/\det L)^{1/n}\). -/
def latticeVolumeScale (L : Submodule ℤ (Space n)) (K : Set (Space n)) : ℝ :=
  (n : ℝ) * (volume.real K / ZLattice.covolume L) ^ (1 / (n : ℝ))

variable (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The invertible lattice coordinates leave the manuscript's scale
unchanged. The equality is exact before imposing the volume cutoff. -/
theorem standardVolumeScale_normalizedBody (K : Set (Space n)) :
    standardVolumeScale (normalizedBody L K) = latticeVolumeScale L K := by
  change (n : ℝ) * volume.real (normalizedBody L K) ^ (1 / (n : ℝ)) = latticeVolumeScale L K
  rw [measureReal_normalizedBody]
  rfl

/-- All moderate-volume product cases for any full-rank lattice, not
only for a lattice basis orthonormal in the ambient metric. The
reverse-volume inequality on the original body and its actual polar
is the sole external quantitative input. -/
theorem moderate_volume_lattice_slice (K : Set (Space n)) (hn : 2 ≤ n)
    (compact : IsCompact K) (origin : (0 : Space n) ∈ interior K) (convex : Convex ℝ K)
    (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤)
    (volumeBound : latticeVolumeScale L K ≤ (16 : ℝ)^n)
    (j : ℕ) (positiveCodimension : 1 ≤ j) (properCodimension : j < n)
    (reverseVolume : ReverseVolumeProductBound K) :
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ Module.finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤
        (6 * ((2 : ℝ)^16 * latticeVolumeScale L K))^j *
          ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ) := by
  obtain ⟨compact', convex', origin', symmetric', spanning'⟩ :=
    normalized_body_conditions L K compact convex origin symmetric spanning
  have scale := standardVolumeScale_normalizedBody L K
  have cutoff : standardVolumeScale (normalizedBody L K) ≤ (16 : ℝ)^n :=
    scale.trans_le volumeBound
  have reverseNormalized := (reverseVolumeProduct_normalized_iff L K).mpr reverseVolume
  have selected := moderate_volume_standard_lattice_slice (normalizedBody L K) hn compact' origin'
    convex' symmetric' spanning' cutoff j positiveCodimension properCodimension reverseNormalized
  rw [scale] at selected
  exact lattice_slice_of_normalized L K j _ selected

#print axioms standardVolumeScale_normalizedBody
#print axioms moderate_volume_lattice_slice

end KiwiLean.R193ArbitraryModerate
