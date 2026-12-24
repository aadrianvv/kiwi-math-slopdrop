import KiwiLean.R400.GoldbergCandidateDilation
import KiwiLean.R400.GoldbergRadius39Classification

/-!
# R400 §1–2: a small unit-disk competitor really gives the (1,2) case

The original radius-39 exclusion is applied to an actual transformed
function and its exact marks, not to supplied counts for some other map.
A competitor below μ<1/39 can then be oriented with one zero, two 1-points
with multiplicities, and expanded to radius 1/μ>39. This is not a
minimizing map, an extremizer theorem, or exclusion of the fixed counts.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergSmallUnitDiskCandidate

open Set Metric UpperExtremal GoldbergCandidateDilation
open GoldbergPositiveUnequalCounts GoldbergMarkingOrientation
noncomputable section

theorem original_unit_disk_counts_of_small_radius {f : ℂ → ℂ} {marks : Finset ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (exactMarks : ∀ a, a ∈ marks ↔ a ∈ unitDisk ∧ (f a = 0 ∨ f a = 1))
    (small : markedRadius f ≤ 1 / 39)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
    let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
    (N₀ = 1 ∧ N₁ = 2) ∨ (N₀ = 2 ∧ N₁ = 1) := by
  have positive : (0 : ℝ) < 39 := by norm_num
  have scaled : 39 * markedRadius f ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ positive).mp small
  have zeros := expand_zero_total positive f marks
  have ones := expand_one_total positive f marks
  have classified := original_positive_unequal_counts_one_and_two (expand 39 f)
    (expand_analytic positive analytic) (expandedMarks 39 positive marks)
    (expand_exact_marks positive exactMarks) (expanded_marks_unit positive exactMarks scaled)
    (by rwa [zeros]) (by rwa [ones]) (by rwa [zeros, ones])
  simpa only [zeros, ones] using classified

theorem markedRadius_orientedFunction (swap : Bool) (f : ℂ → ℂ) :
    markedRadius (orientedFunction swap f) = markedRadius f := by
  simp only [markedRadius, orientedFunction_same_marked_points]

theorem exists_fixed_counts_orientation {f : ℂ → ℂ} {marks : Finset ℂ}
    (classified : ((∑ a ∈ marks, goldbergZeroMultiplicity f a) = 1 ∧
      (∑ a ∈ marks, goldbergOneMultiplicity f a) = 2) ∨
      ((∑ a ∈ marks, goldbergZeroMultiplicity f a) = 2 ∧
      (∑ a ∈ marks, goldbergOneMultiplicity f a) = 1)) :
    ∃ swap : Bool,
      (∑ a ∈ marks, goldbergZeroMultiplicity (orientedFunction swap f) a) = 1 ∧
      (∑ a ∈ marks, goldbergOneMultiplicity (orientedFunction swap f) a) = 2 := by
  rcases classified with ⟨z, o⟩ | ⟨z, o⟩
  · refine ⟨false, ?_, ?_⟩
    · simpa only [orientedFunction_zeroMultiplicity, Bool.false_eq_true, ↓reduceIte] using z
    · simpa only [orientedFunction_oneMultiplicity, Bool.false_eq_true, ↓reduceIte] using o
  · refine ⟨true, ?_, ?_⟩
    · simpa only [orientedFunction_zeroMultiplicity, ↓reduceIte] using o
    · simpa only [orientedFunction_oneMultiplicity, ↓reduceIte] using z

/-- An actual competitor beating μ enters the fixed-count problem.
The returned map is literally the dilation of f or 1−f, and the
finite list is literally the dilated original finite list. -/
theorem beating_candidate_enters_fixed_counts {μ : ℝ} {f : ℂ → ℂ} {marks : Finset ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (exactMarks : ∀ a, a ∈ marks ↔ a ∈ unitDisk ∧ (f a = 0 ∨ f a = 1))
    (muSmall : μ < 1 / 39) (beats : markedRadius f < μ)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    ∃ (swap : Bool) (positive : 0 < μ⁻¹),
      let R := μ⁻¹
      let g := expand R (orientedFunction swap f)
      let enlarged := expandedMarks R positive marks
      39 < R ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) R) ∧
      (∀ z, z ∈ enlarged ↔ z ∈ ball (0 : ℂ) R ∧ (g z = 0 ∨ g z = 1)) ∧
      (∀ z ∈ enlarged, ‖z‖ < 1) ∧
      (∑ z ∈ enlarged, goldbergZeroMultiplicity g z) = 1 ∧
      (∑ z ∈ enlarged, goldbergOneMultiplicity g z) = 2 := by
  have nonempty : marks.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => by
    simp [eq] at zeroPositive)
  obtain ⟨a, ha⟩ := nonempty
  have rhoNonneg : 0 ≤ markedRadius f :=
    (norm_nonneg a).trans (norm_le_markedRadius ((exactMarks a).mp ha).1 ((exactMarks a).mp ha).2)
  have muPositive : 0 < μ := rhoNonneg.trans_lt beats
  have Rpositive : 0 < μ⁻¹ := inv_pos.mpr muPositive
  have big : 39 < μ⁻¹ := by
    have below := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 39)).mp muSmall
    rw [← one_div]
    exact (lt_div_iff₀ muPositive).mpr (by simpa only [mul_comm] using below)
  obtain ⟨swap, zeros, ones⟩ := exists_fixed_counts_orientation
    (original_unit_disk_counts_of_small_radius analytic exactMarks (beats.trans muSmall).le
      zeroPositive onePositive different)
  let h := orientedFunction swap f
  have originalMarks := orientedFunction_exact_marks swap exactMarks
  have hBeats : markedRadius h < μ := (markedRadius_orientedFunction swap f).symm ▸ beats
  have strict : μ⁻¹ * markedRadius h < 1 :=
    (mul_lt_mul_of_pos_left hBeats Rpositive).trans_eq (inv_mul_cancel₀ muPositive.ne')
  refine ⟨swap, Rpositive, big, expand_analytic Rpositive (orientedFunction_analytic swap analytic),
    expand_exact_marks Rpositive originalMarks, ?_,
    (expand_zero_total Rpositive h marks).trans zeros, (expand_one_total Rpositive h marks).trans ones⟩
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨inside, value⟩ := (originalMarks v).mp hv
  exact (norm_stretch Rpositive v).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_markedRadius inside value) Rpositive.le) |>.trans_lt strict

end
end KiwiLean.R400.GoldbergSmallUnitDiskCandidate

#print axioms KiwiLean.R400.GoldbergSmallUnitDiskCandidate.original_unit_disk_counts_of_small_radius
#print axioms KiwiLean.R400.GoldbergSmallUnitDiskCandidate.beating_candidate_enters_fixed_counts
