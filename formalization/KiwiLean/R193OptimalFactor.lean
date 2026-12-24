import KiwiLean.R193ReverseVolumeSupplier
import KiwiLean.R193DiscreteSlicingLower

/-!
# R193: the optimal volume-normalized slicing factor

A universal factor multiplies the same volume radius to the codimension
power in every admissible body and full-rank lattice. The upper bound
uses the checked slicing theorem. For the lower bound, the actual
crosspolytope in the standard lattice forces the factor even when its
section is allowed to be any real plane of the given dimension.
Both bounds therefore apply to one infimum, without assuming attainment.
-/

set_option autoImplicit false

open Set MeasureTheory Module

namespace KiwiLean.R193OptimalFactor

open R193UpperCollision (Space)
open R193LatticeNormalization (LatticeSpannedIn)
open R193ArbitraryModerate (latticeVolumeScale)

noncomputable section

/-- The manuscript's volume radius v, without the dimension factor n. -/
def normalizedVolumeRadius {n : ℕ} (L : Submodule ℤ (Space n)) (K : Set (Space n)) : ℝ :=
  (volume.real K / ZLattice.covolume L) ^ (1 / (n : ℝ))

/-- A factor for every origin-symmetric convex body with full lattice span. -/
def IsUniversalSliceFactor (n j : ℕ) (D : ℝ) : Prop :=
  ∀ (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Set (Space n)),
    IsCompact K → Convex ℝ K → (0 : Space n) ∈ interior K →
    (∀ x ∈ K, -x ∈ K) → Submodule.span ℝ (K ∩ (L : Set (Space n))) = ⊤ →
    ∃ H : Submodule ℝ (Space n), LatticeSpannedIn L H ∧ finrank ℝ H = n-j ∧
      ((K ∩ (L : Set (Space n))).ncard : ℝ) ≤ D * normalizedVolumeRadius L K ^ j *
        ((K ∩ (H : Set (Space n)) ∩ (L : Set (Space n))).ncard : ℝ)

/-- The infimum of the universal volume-normalized factors. -/
def optimalSlicingFactor (n j : ℕ) : ℝ :=
  sInf {D : ℝ | IsUniversalSliceFactor n j D}

/-- The exact explicit upper factor from the manuscript. -/
theorem upper_is_universal {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (proper : j < n) :
    IsUniversalSliceFactor n j ((6 * (2 : ℝ)^16 * n)^j) := by
  intro L _ _ K compact convex origin symmetric spanning
  obtain ⟨H, sp, dim, bound⟩ :=
    R193ReverseVolumeSupplier.lattice_slice L K hn compact convex origin symmetric spanning
      j hj proper
  refine ⟨H, sp, dim, ?_⟩
  simpa only [latticeVolumeScale, normalizedVolumeRadius, mul_pow, mul_assoc] using bound

private theorem cross_origin (n : ℕ) :
    (0 : Space n) ∈ interior (R193.crosspolytope n) := by
  let B : Set (Space n) := {x | R193.mass x < 1}
  have openB : IsOpen B := isOpen_lt (R193.continuous_mass n) continuous_const
  have subB : B ⊆ R193.crosspolytope n := fun _ hx => (show R193.mass _ < 1 from hx).le
  exact interior_maximal subB openB (by simp [B, R193.mass])

private theorem cross_spans (n : ℕ) :
    Submodule.span ℝ (R193.crosspolytope n ∩ (R193.standardLattice n : Set (Space n))) = ⊤ := by
  apply top_unique
  rw [← R193.fullPoints_spans n]
  apply Submodule.span_mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(R193.mem_fullPoints_iff z).mp hz,
    (R193.mem_standardLattice_iff _).mpr ⟨z, rfl⟩⟩

/-- The lower-bound witness counts the same real lattice points as the upper theorem. -/
private theorem section_count {n : ℕ} (H : Submodule ℝ (Space n)) :
    (R193.crosspolytope n ∩ (H : Set (Space n)) ∩
        (R193.standardLattice n : Set (Space n))).ncard = (R193.realSlicePoints H).card := by
  have exactSet : (R193.realSlicePoints H : Set (Space n)) =
      R193.crosspolytope n ∩ (H : Set (Space n)) ∩ (R193.standardLattice n : Set (Space n)) := by
    ext x
    simp only [Finset.mem_coe, R193.mem_realSlicePoints_iff, Set.mem_inter_iff, and_assoc]
    rfl
  rw [← exactSet, Set.ncard_coe_finset]

/-- The standard-lattice crosspolytope constrains every universal factor. -/
theorem lower_of_universal {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (proper : j < n)
    {D : ℝ} (good : IsUniversalSliceFactor n j D) : ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ D := by
  let L := R193.standardLattice n
  let _ : DiscreteTopology L := by unfold L R193.standardLattice; infer_instance
  let _ : IsZLattice ℝ L := by unfold L R193.standardLattice; infer_instance
  obtain ⟨H, _, dim, bound⟩ := good L (R193.crosspolytope n) (R193.isCompact_crosspolytope n)
    R193.convex_crosspolytope (cross_origin n) (fun _ hx => R193.neg_mem_crosspolytope_iff.mpr hx)
    (cross_spans n)
  have atTop := section_count (⊤ : Submodule ℝ (Space n))
  rw [Submodule.top_coe, Set.inter_univ] at atTop
  have radius_eq : normalizedVolumeRadius L (R193.crosspolytope n) = R193.volumeRadius n := rfl
  change ((R193.crosspolytope n ∩ (R193.standardLattice n : Set (Space n))).ncard : ℝ) ≤
    D * normalizedVolumeRadius L (R193.crosspolytope n) ^ j *
      ((R193.crosspolytope n ∩ (H : Set (Space n)) ∩
        (R193.standardLattice n : Set (Space n))).ncard : ℝ) at bound
  rw [atTop, section_count, radius_eq] at bound
  exact R193.discreteSlicingLowerBound_real hn hj proper ⟨H, dim, bound⟩

/-- Both bounds for the same infimum of universal volume-normalized factors. -/
theorem optimal_slicing_factor_bounds {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (proper : j < n) :
    ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ optimalSlicingFactor n j ∧
      optimalSlicingFactor n j ≤ (6 * (2 : ℝ)^16 * n)^j := by
  let F := {D : ℝ | IsUniversalSliceFactor n j D}
  have cap : (6 * (2 : ℝ)^16 * n)^j ∈ F := upper_is_universal hn hj proper
  have low (D : ℝ) (h : D ∈ F) : ((n : ℝ) / (2 * Real.exp 1)) ^ j ≤ D :=
    lower_of_universal hn hj proper h
  exact ⟨le_csInf ⟨_, cap⟩ low, csInf_le ⟨_, low⟩ cap⟩

end

end KiwiLean.R193OptimalFactor
