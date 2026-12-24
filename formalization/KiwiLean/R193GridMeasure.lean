import KiwiLean.R193LargeVolumeGrid
import KiwiLean.R193SectionLatticeTopology
import KiwiLean.R193CoveringComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# R193 §3: actual counts at the ambient and final section endpoints

The upper-grid range lattice is the same covolume-one lattice as in
the lower example. A section's actual lattice is discrete, and its
already-proved finite lattice-spanning condition supplies the full
rank needed to form its covolume. Apply the Haar comparison (8) to the
two actual covering witnesses from the short restriction chain.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace KiwiLean.R193GridMeasure

open R193UpperCollision (Space realGrid LatticeSpanned closedPolar)
open R193LargeVolumeGrid (standardLattice latticeIn latticeIn_spans_iff RestrictionState
  large_volume_hard_branch_small_endpoint_cover)
open R193SectionLatticeTopology (discreteTopology_standardGrid discreteTopology_standardGrid_comap
  covolume_standardGrid)
open R193Minima (SpansWithLatticePoints initialMinimaProduct)
open R193ProductEndpoint (standardVolumeScale ReverseVolumeProductBound)

variable {n : ℕ}

/-- The actual range lattice is discrete. -/
instance standardLattice_discreteTopology (n : ℕ) : DiscreteTopology (standardLattice n) :=
  discreteTopology_standardGrid n

/-- The actual range lattice spans the ambient real space. -/
instance standardLattice_isZLattice (n : ℕ) : IsZLattice ℝ (standardLattice n) :=
  ⟨R193LargeVolumeGrid.standardLattice_spans⟩

/-- No spanning assumption is needed for discreteness of the actual
intersection lattice in a real section. -/
instance latticeIn_discreteTopology (H : Submodule ℝ (Space n)) : DiscreteTopology (latticeIn H) :=
  discreteTopology_standardGrid_comap H

/-- For a lattice-spanned section its actual intersection lattice is a
full-rank lattice in the real section itself. -/
theorem latticeIn_isZLattice (H : Submodule ℝ (Space n)) (spanned : LatticeSpanned H) :
    IsZLattice ℝ (latticeIn H) :=
  ⟨(latticeIn_spans_iff H).mpr spanned⟩

/-- The actual range lattice, not a newly chosen lattice, has covolume
one in product Lebesgue volume. -/
theorem standardLattice_covolume (n : ℕ) : ZLattice.covolume (standardLattice n) = 1 :=
  covolume_standardGrid n

private theorem coe_standardLattice :
    (standardLattice n : Set (Space n)) = Set.range (@realGrid n) :=
  Set.ext fun _ => R193LargeVolumeGrid.mem_standardLattice_iff

/-- Section counts in its own vector space and in the ambient space are
identical, via the actual subtype inclusion. -/
theorem section_count_eq_ambient (H : Submodule ℝ (Space n)) (K : Set (Space n)) :
    ((H.subtype ⁻¹' K) ∩ (latticeIn H : Set H)).ncard =
      (K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard := by
  have image :
      H.subtype '' ((H.subtype ⁻¹' K) ∩ (latticeIn H : Set H)) =
        K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n) := by
    ext x
    constructor
    · rintro ⟨y, ⟨inBody, inLattice⟩, rfl⟩
      exact ⟨⟨inBody, y.property⟩, R193LargeVolumeGrid.mem_standardLattice_iff.mp inLattice⟩
    · rintro ⟨⟨inBody, inSection⟩, inGrid⟩
      exact ⟨⟨x, inSection⟩, ⟨inBody, R193LargeVolumeGrid.mem_standardLattice_iff.mpr inGrid⟩, rfl⟩
  rw [← image, Set.ncard_image_of_injective _ H.subtype_injective]

/-- The two inequalities in (8) at the ambient endpoint, already
written with ambient standard-grid counts and volume. -/
theorem ambient_count_between_scaled_volumes (K : Set (Space n)) {r : ℝ}
    (nonnegative : 0 ≤ r) (small : r ≤ 1) (compact : IsCompact K) (convex : Convex ℝ K)
    (symmetric : ∀ x ∈ K, -x ∈ K)
    (cover : ∀ x : Space n, ∃ y ∈ standardLattice n, x-y ∈ r • K) :
    (1-r)^n * volume.real K ≤ ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (1+r)^n * volume.real K := by
  have witness (x : Space n) : ∃ y : standardLattice n, x - (y : Space n) ∈ r • K := by
    obtain ⟨y, inLattice, hit⟩ := cover x
    exact ⟨⟨y, inLattice⟩, hit⟩
  have bound := R193CoveringComparison.lattice_count_between_scaled_volumes (standardLattice n) volume
    K nonnegative small compact convex symmetric witness
  simpa only [Module.finrank_fin_fun, standardLattice_covolume, div_one, coe_standardLattice] using bound

/-- The two inequalities in (8) in an actual lattice-spanned section,
using any additive Haar measure on that section. The lattice count
is written in the ambient space to match the slicing theorem. -/
theorem section_count_between_scaled_volumes (H : Submodule ℝ (Space n)) (spanned : LatticeSpanned H)
    (ν : Measure H) [ν.IsAddHaarMeasure] (K : Set (Space n)) {r : ℝ}
    (nonnegative : 0 ≤ r) (small : r ≤ 1) (compact : IsCompact K) (convex : Convex ℝ K)
    (symmetric : ∀ x ∈ K, -x ∈ K)
    (cover : ∀ x : H, ∃ y ∈ latticeIn H, x-y ∈ r • (H.subtype ⁻¹' K)) :
    (1-r)^(Module.finrank ℝ H) * (ν.real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) ν) ≤
      ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) ∧
    ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) ≤
      (1+r)^(Module.finrank ℝ H) * (ν.real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) ν) := by
  let _ : IsZLattice ℝ (latticeIn H) := latticeIn_isZLattice H spanned
  have sectionCompact : IsCompact (H.subtype ⁻¹' K) :=
    (H.isClosedEmbedding_subtype H.closed_of_finiteDimensional).isCompact_preimage compact
  have sectionSymmetric (x : H) (inside : x ∈ H.subtype ⁻¹' K) : -x ∈ H.subtype ⁻¹' K :=
    symmetric (x : Space n) inside
  have witness (x : H) : ∃ y : latticeIn H, x - (y : H) ∈ r • (H.subtype ⁻¹' K) := by
    obtain ⟨y, inLattice, hit⟩ := cover x
    exact ⟨⟨y, inLattice⟩, hit⟩
  have bound := R193CoveringComparison.lattice_count_between_scaled_volumes (latticeIn H) ν
    (H.subtype ⁻¹' K) nonnegative small sectionCompact (convex.linear_preimage H.subtype) sectionSymmetric witness
  simpa only [section_count_eq_ambient] using bound

/-- Apply (8) to both actual endpoints of the large-volume hard branch.
The upper ambient and lower section inequalities are the directions
needed for (145). The sectional volume may use whichever additive
Haar normalization is used in (9). -/
theorem large_volume_hard_branch_endpoint_counts
    (K : Set (Space n)) (hn : 2 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (spanning : SpansWithLatticePoints K) (reverseVolume : ReverseVolumeProductBound K)
    {j : ℕ} (positiveCodimension : 1 ≤ j) (smallCodimension : 2*j < n)
    (largeVolume : (16 : ℝ)^n < standardVolumeScale K)
    (hardProduct : (1/2 : ℝ)^n * standardVolumeScale K^j < initialMinimaProduct (closedPolar K) j) :
    ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (1+1/(4*(n : ℝ)))^n * volume.real K ∧
    ∃ H : Submodule ℝ (Space n), RestrictionState K j H ∧
      ∀ (ν : Measure H) [ν.IsAddHaarMeasure],
        (1-1/(4*(n : ℝ)))^(n-j) * (ν.real (H.subtype ⁻¹' K) / ZLattice.covolume (latticeIn H) ν) ≤
          ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨ambientCover, H, state, sectionCover⟩ :=
    large_volume_hard_branch_small_endpoint_cover K hn compact convex origin symmetric spanning reverseVolume
      positiveCodimension smallCodimension largeVolume hardProduct
  have nReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have denominator : 0 < 4 * (n : ℝ) := by linarith
  have nonnegative : 0 ≤ 1 / (4 * (n : ℝ)) := div_nonneg zero_le_one denominator.le
  have small : 1 / (4 * (n : ℝ)) ≤ 1 := (div_le_one₀ denominator).mpr (by linarith)
  refine ⟨(ambient_count_between_scaled_volumes K nonnegative small compact convex symmetric ambientCover).2,
    H, state, ?_⟩
  intro ν _
  have lower :=
    (section_count_between_scaled_volumes H state.1 ν K nonnegative small compact convex symmetric sectionCover).1
  rwa [state.2.1] at lower

#print axioms standardLattice_isZLattice
#print axioms latticeIn_isZLattice
#print axioms section_count_eq_ambient
#print axioms ambient_count_between_scaled_volumes
#print axioms section_count_between_scaled_volumes
#print axioms large_volume_hard_branch_endpoint_counts

end KiwiLean.R193GridMeasure
