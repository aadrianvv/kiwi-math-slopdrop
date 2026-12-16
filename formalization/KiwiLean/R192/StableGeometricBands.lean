import KiwiLean.R192.StableJumpScaling
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# R192 §1: finite geometric bands compatible with each anchor scale

For positive `r ≠ 1`, use the base `r` or `r⁻¹` as needed.
The unit anchor has base 2 and the identity index shift. The
bands cover the positive line, and jump dilation transports
their actual marked intensity measures exactly by an index shift.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R192.StableGeometricBands

open PositiveStableLaw StableJumpScaling

/-- A band base greater than one, including at the unit anchor. -/
noncomputable def bandBase (r : ℝ) : ℝ :=
  if 1 < r then r else if r < 1 then r⁻¹ else 2

/-- Dilation sends index k to k + bandShift r. -/
noncomputable def bandShift (r : ℝ) : ℤ :=
  if 1 < r then 1 else if r < 1 then -1 else 0

theorem bandBase_one : bandBase 1 = 2 := by simp [bandBase]

theorem bandShift_one : bandShift 1 = 0 := by simp [bandShift]

theorem bandBase_gt_one {r : ℝ} (hr : 0 < r) : 1 < bandBase r := by
  unfold bandBase
  split_ifs with hi hj
  · exact hi
  · exact (one_lt_inv₀ hr).mpr hj
  · norm_num

theorem bandBase_pow_shift {r : ℝ} (_hr : 0 < r) :
    bandBase r ^ bandShift r = r := by
  unfold bandBase bandShift
  rcases lt_trichotomy r 1 with before | same | after
  · simp [not_lt_of_gt before, before]
  · simp [same]
  · simp [after]

/-- Half-open positive-line bands really partition the line
without counting a boundary jump twice. -/
def band (q : ℝ) (k : ℤ) : Set ℝ := Ico (q ^ k) (q ^ (k + 1))

theorem measurableSet_band (q : ℝ) (k : ℤ) : MeasurableSet (band q k) := measurableSet_Ico

theorem band_subset_positive {q : ℝ} (hq : 0 < q) (k : ℤ) :
    band q k ⊆ Ioi (0 : ℝ) := fun _ ht => (zpow_pos hq _).trans_le ht.1

theorem iUnion_band {q : ℝ} (hq : 1 < q) : ⋃ k : ℤ, band q k = Ioi (0 : ℝ) := by
  ext t
  rw [mem_iUnion]
  exact ⟨fun ⟨k, ht⟩ => band_subset_positive (zero_lt_one.trans hq) k ht,
    fun ht => exists_mem_Ico_zpow ht hq⟩

theorem pairwiseDisjoint_band {q : ℝ} (hq : 1 < q) :
    Pairwise (fun i j : ℤ => Disjoint (band q i) (band q j)) := by
  intro i j ne
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  rcases lt_or_gt_of_ne ne with h | h
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ hq.le (show i + 1 ≤ j by omega)).trans hj.1)) hi.2
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ hq.le (show j + 1 ≤ i by omega)).trans hi.1)) hj.2

theorem preimage_band_zpow {q : ℝ} (hq : 0 < q) (k d : ℤ) :
    (fun t : ℝ => q ^ d * t) ⁻¹' band q (k + d) = band q k := by
  ext t
  change (q ^ (k + d) ≤ q ^ d * t ∧ q ^ d * t < q ^ (k + d + 1)) ↔
    (q ^ k ≤ t ∧ t < q ^ (k + 1))
  have lo : q ^ (k + d) = q ^ d * q ^ k := by rw [add_comm k d, zpow_add₀ hq.ne']
  have hi : q ^ (k + d + 1) = q ^ d * q ^ (k + 1) := by
    rw [show k + d + 1 = d + (k + 1) by omega, zpow_add₀ hq.ne']
  rw [lo, hi, mul_le_mul_iff_right₀ (zpow_pos hq d), mul_lt_mul_iff_right₀ (zpow_pos hq d)]

theorem preimage_band_scale {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (fun t : ℝ => r * t) ⁻¹' band (bandBase r) (k + bandShift r) = band (bandBase r) k := by
  have funEq : (fun t : ℝ => r * t) = (fun t : ℝ => bandBase r ^ bandShift r * t) := by
    rw [bandBase_pow_shift hr]
  rw [funEq, preimage_band_zpow (zero_lt_one.trans (bandBase_gt_one hr))]

/-- A finite band stays away from zero; the actual jump power
density is integrable on its enclosing compact interval. -/
theorem jumpMeasure_band_lt_top (α : ℝ) {q : ℝ} (hq : 0 < q) (k : ℤ) :
    jumpMeasure α (band q k) < ∞ := by
  let f (t : ℝ) : ℝ := (α / Real.Gamma (1 - α)) * t ^ (-1 - α)
  have cont : ContinuousOn f (Icc (q ^ k) (q ^ (k + 1))) :=
    (continuousOn_id.rpow_const (fun t ht =>
      Or.inl (ne_of_gt ((zpow_pos hq k).trans_le ht.1)))).const_mul _
  have fi : IntegrableOn f (band q k) :=
    cont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  change ((volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (f t))) (band q k) < ∞
  rw [withDensity_apply _ (measurableSet_band q k), Measure.restrict_restrict (measurableSet_band q k),
    inter_eq_left.mpr (band_subset_positive hq k)]
  refine (lintegral_mono (fun t => ?_)).trans_lt
    ((hasFiniteIntegral_def f _).mp fi.hasFiniteIntegral)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

variable {A : Type*} [MeasurableSpace A]

def markedBand (q : ℝ) (k : ℤ) : Set (ℝ × A) := band q k ×ˢ Set.univ

theorem measurableSet_markedBand (q : ℝ) (k : ℤ) : MeasurableSet (markedBand (A := A) q k) :=
  (measurableSet_band q k).prod MeasurableSet.univ

theorem markedBand_lt_top (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ)
    {q : ℝ} (hq : 0 < q) (k : ℤ) :
    ((jumpMeasure α).prod ν) (markedBand q k) < ∞ := by
  rw [markedBand, Measure.prod_prod]
  exact ENNReal.mul_lt_top (jumpMeasure_band_lt_top α hq k) (measure_lt_top _ _)

noncomputable def markedDilation (A : Type*) [MeasurableSpace A] {r : ℝ} (hr : 0 < r) :
    (ℝ × A) ≃ᵐ (ℝ × A) :=
  (MeasurableEquiv.mulLeft₀ r hr.ne').prodCongr (MeasurableEquiv.refl A)

theorem preimage_markedBand_scale {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (markedDilation A hr) ⁻¹' markedBand (bandBase r) (k + bandShift r) =
      markedBand (bandBase r) k := by
  ext z
  change r * z.1 ∈ band (bandBase r) (k + bandShift r) ∧ z.2 ∈ Set.univ ↔
    z.1 ∈ band (bandBase r) k ∧ z.2 ∈ Set.univ
  have eq : r * z.1 ∈ band (bandBase r) (k + bandShift r) ↔ z.1 ∈ band (bandBase r) k := by
    change z.1 ∈ (fun t : ℝ => r * t) ⁻¹' band (bandBase r) (k + bandShift r) ↔ _
    rw [preimage_band_scale hr k]
  exact and_congr_left' eq

/-- Marked intensity on a single band transforms by the correct
scalar multiplier and exactly one index shift (or zero at r=1). -/
theorem map_restricted_markedBand (ν : Measure A) [SFinite ν] (α : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Measure.map (markedDilation A hr)
      (((jumpMeasure α).prod ν).restrict (markedBand (bandBase r) k)) =
      ENNReal.ofReal (r ^ α) •
        (((jumpMeasure α).prod ν).restrict (markedBand (bandBase r) (k + bandShift r))) := by
  rw [← preimage_markedBand_scale hr k, ← (markedDilation A hr).measurableEmbedding.restrict_map]
  change (Measure.map (Prod.map (fun t : ℝ => r * t) id) ((jumpMeasure α).prod ν)).restrict _ = _
  rw [map_markedIntensity_mul ν α hr, Measure.restrict_smul]

end KiwiLean.R192.StableGeometricBands
