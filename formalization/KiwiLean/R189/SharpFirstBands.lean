import KiwiLean.R189.SharpDyadicGrid
import KiwiLean.R189.WindingOutsideIntegral

/-!
# R189 small peels: genuine clipped first-range band sets

The source first outside range is X≤Bσ, not the entire larger
rational band. Keep actual minimum X in the measurable event and
round only the geometric volume estimate to the band endpoint Y.
The same scalar lower grid indices work without the coarse σ≤1/H.
-/

noncomputable section

open MeasureTheory Set
open KiwiLean.R189.IntermediateScaleGaussian KiwiLean.R189.SharpDyadicGrid
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingMinimumScale
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingOutsideIntegral
open KiwiLean.R189.WindingRationalWindows KiwiLean.R189.WindingBandIntegral

namespace KiwiLean.R189.SharpFirstBands

/-- Actual band and its charging radius. The upper endpoint may lie
above Bσ, but is at most twice the scale at any point in the band. -/
theorem sharp_bandIndex_data {σ x : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (xLower : Real.sqrt 2 ≤ x) (xUpper : x ≤ 1 / σ ^ 2) :
    let n := bandIndex x
    bandLower n ≤ x ∧ x ≤ bandUpper n ∧ bandUpper n ≤ 2 * x ∧
      lowerGridIndex n ≤ scaleCount σ := by
  intro n
  have rootOne : (1 : ℝ) ≤ x :=
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 2)).trans xLower
  have count := grid_count_bounds σPositive σCap
  have firstGrid : 1 ≤ scaleCount σ := by
    have : (1 : ℝ) ≤ (scaleCount σ : ℝ) := by linarith only [count.1, count.2.1]
    exact_mod_cast this
  by_cases first : x < 2
  · have nZero : n = 0 := by
      change (if x < 2 then 0 else ⌊Real.log x / Real.log 2⌋₊) = 0
      exact ite_eq_left first
    have upperBasic : (2 : ℝ) ≤ 2 * x := by linarith only [rootOne]
    rw [nZero, bandLower_zero]
    change Real.sqrt 2 ≤ x ∧ x ≤ (2 : ℝ) ^ (0 + 1 : ℕ) ∧
      (2 : ℝ) ^ (0 + 1 : ℕ) ≤ 2 * x ∧ lowerGridIndex 0 ≤ scaleCount σ
    exact ⟨xLower, by simpa only [zero_add, pow_one] using first.le,
      by simpa only [zero_add, pow_one] using upperBasic,
      by simpa [lowerGridIndex] using firstGrid⟩
  · let t := Real.log x / Real.log 2
    have nDef : n = ⌊t⌋₊ := by
      change (if x < 2 then 0 else ⌊Real.log x / Real.log 2⌋₊) = _
      exact ite_eq_right first
    have xTwo : 2 ≤ x := le_of_not_gt first
    have xPositive : 0 < x := zero_lt_two.trans_le xTwo
    have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have tOne : 1 ≤ t := (le_div_iff₀ logTwoPos).mpr
      (by simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) xTwo)
    have tNonneg : 0 ≤ t := zero_le_one.trans tOne
    have nOne : 1 ≤ n := by
      rw [nDef]
      exact (Nat.le_floor_iff tNonneg).mpr (by simpa only [Nat.cast_one] using tOne)
    have nNonzero : n ≠ 0 := by omega
    have nLe : (n : ℝ) ≤ t := by rw [nDef]; exact Nat.floor_le tNonneg
    have nSucc : t < (n : ℝ) + 1 := by rw [nDef]; exact Nat.lt_floor_add_one t
    have tTimes : t * Real.log 2 = Real.log x := div_mul_cancel₀ _ logTwoPos.ne'
    have lower : (2 : ℝ) ^ n ≤ x := by
      apply (Real.log_le_log_iff (pow_pos (by norm_num) n) xPositive).mp
      rw [Real.log_pow, ← tTimes]
      exact mul_le_mul_of_nonneg_right nLe logTwoPos.le
    have upper : x ≤ (2 : ℝ) ^ (n + 1) := by
      apply (Real.log_le_log_iff xPositive (pow_pos (by norm_num) _)).mp
      rw [Real.log_pow, Nat.cast_succ, ← tTimes]
      exact mul_le_mul_of_nonneg_right nSucc.le logTwoPos.le
    have endpointUpper : bandUpper n ≤ 2 * x := by
      rw [bandUpper, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left lower zero_le_two
    have logXLe : Real.log x ≤ 2 * Real.log (1 / σ) := by
      calc
        _ ≤ Real.log (1 / σ ^ 2) := Real.log_le_log xPositive xUpper
        _ = _ := by rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; ring
    have tLe : t ≤ 2 * (Real.log (1 / σ) / Real.log 2) := by
      change Real.log x / Real.log 2 ≤ _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right logXLe logTwoPos.le
    have countLower :
        4 * (Real.log (1 / σ) / Real.log 2) ≤ (scaleCount σ : ℝ) := Nat.le_ceil _
    have indexLeReal : 2 * (n : ℝ) ≤ (scaleCount σ : ℝ) :=
      by linarith only [nLe, tLe, countLower]
    have indexLe : lowerGridIndex n ≤ scaleCount σ := by
      rw [lowerGridIndex, ite_eq_right nNonzero]
      exact_mod_cast indexLeReal
    exact ⟨by rw [bandLower_of_ne_zero nNonzero]; exact lower, upper, endpointUpper, indexLe⟩

/-- The actual first outside range X≤Bσ. -/
def firstOutsideWindow (B s σ : ℝ) : Set ℝ :=
  outsideWindow B s ∩ minimumX B s ⁻¹' Iic (B * σ)

def firstLevel (B s σ : ℝ) (n : ℕ) : Set ℝ :=
  firstOutsideWindow B s σ ∩ (fun τ => bandIndex (minimumX B s τ)) ⁻¹' {n}

/-- Use only genuine possible band indices and the clipped radius cap. -/
def firstLevels (B σ : ℝ) : Finset ℕ :=
  (Finset.range (scaleCount σ + 1)).filter fun n =>
    bandUpper n ≤ 2 * (B * σ) ∧ lowerGridIndex n ≤ scaleCount σ

theorem measurable_firstOutsideWindow {B s σ : ℝ} (bPositive : 0 < B) (sPositive : 0 < s) :
    MeasurableSet (firstOutsideWindow B s σ) :=
  (measurable_outsideWindow B s).inter (measurable_minimumX bPositive sPositive measurableSet_Iic)

theorem measurable_firstLevel {B s σ : ℝ} (bPositive : 0 < B) (sPositive : 0 < s) (n : ℕ) :
    MeasurableSet (firstLevel B s σ n) :=
  (measurable_firstOutsideWindow bPositive sPositive).inter
    ((measurable_bandIndex.comp (measurable_minimumX bPositive sPositive)) (measurableSet_singleton n))

theorem firstLevel_disjoint (B s σ : ℝ) {n m : ℕ} (hne : n ≠ m) :
    Disjoint (firstLevel B s σ n) (firstLevel B s σ m) := by
  refine Set.disjoint_left.mpr fun τ hn hm => hne ?_
  have eqn : bandIndex (minimumX B s τ) = n := hn.2
  have eqm : bandIndex (minimumX B s τ) = m := hm.2
  exact eqn.symm.trans eqm

theorem firstOutside_eq_level_union {σ B s : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (bPositive : 0 < B) (sPositive : 0 < s)
    (minUpper : ∀ τ ∈ outsideWindow B s, minimumX B s τ ≤ 1 / σ ^ 2) :
    firstOutsideWindow B s σ = ⋃ n ∈ firstLevels B σ, firstLevel B s σ n := by
  ext τ
  constructor
  · intro outside
    let n := bandIndex (minimumX B s τ)
    have lower := (minimumX_bounds_off_central bPositive sPositive outside.1.2
      (abs_le.mpr outside.1.1)).1
    obtain ⟨_, _, yDouble, grid⟩ := sharp_bandIndex_data σPositive σCap lower (minUpper τ outside.1)
    have yAbove : bandUpper n ≤ 2 * (B * σ) :=
      yDouble.trans (mul_le_mul_of_nonneg_left outside.2 (by norm_num))
    have nLe : n ≤ scaleCount σ := (lowerGridIndex_ge n).trans grid
    have nIn : n ∈ firstLevels B σ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le nLe), yAbove, grid⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨nIn, outside, rfl⟩⟩
  · intro inside
    obtain ⟨n, hn⟩ := mem_iUnion.mp inside
    exact ((mem_iUnion.mp hn).2).1

theorem firstLevel_minimum_bounds {σ B s : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (bPositive : 0 < B) (sPositive : 0 < s)
    (minUpper : ∀ τ ∈ outsideWindow B s, minimumX B s τ ≤ 1 / σ ^ 2)
    {n : ℕ} {τ : ℝ} (inLevel : τ ∈ firstLevel B s σ n) :
    bandLower n ≤ minimumX B s τ ∧ minimumX B s τ ≤ bandUpper n := by
  have low := (minimumX_bounds_off_central bPositive sPositive inLevel.1.1.2
    (abs_le.mpr inLevel.1.1.1)).1
  obtain ⟨left, right, _, _⟩ := sharp_bandIndex_data σPositive σCap low (minUpper τ inLevel.1.1)
  have index : bandIndex (minimumX B s τ) = n := inLevel.2
  rw [index] at left right
  exact ⟨left, right⟩

theorem firstLevel_subset_smallX {σ B s : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (bPositive : 0 < B) (sPositive : 0 < s)
    (minUpper : ∀ τ ∈ outsideWindow B s, minimumX B s τ ≤ 1 / σ ^ 2)
    (n : ℕ) :
    firstLevel B s σ n ⊆ smallXWindow B s (bandUpper n) := by
  intro τ h
  have bound := firstLevel_minimum_bounds σPositive σCap bPositive sPositive minUpper h
  obtain ⟨q, p, primitive, exactScale⟩ := minimumX_attained_primitive bPositive sPositive τ
  exact ⟨h.1.1.1, q, p, primitive.ne_zero_or_ne_zero, exactScale.trans_le bound.2⟩

end KiwiLean.R189.SharpFirstBands
