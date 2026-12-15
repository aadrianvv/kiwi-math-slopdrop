import KiwiLean.R193VolumeChain
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# R193: from coordinate Brunn–Minkowski to the section volume premise

A positive-dimensional coordinate Brunn–Minkowski theorem is a local
input, with the signature used by Jonathan Ho's published development.
Apply it to a compact set and its reflection, remove the positive root,
and account for the factor of one half by Haar dilation. Then transport
along a real linear coordinate equivalence and Haar uniqueness. The
zero-dimensional case is a direct inclusion in a subsingleton space.
-/

set_option autoImplicit false

open MeasureTheory Measure
open scoped Pointwise ENNReal

noncomputable section

namespace KiwiLean.R193MidpointInterop

open R193SectionVolume (MidpointDifferenceVolumeBound)
open R193VolumeChain (UniformMidpointDifference)

/-- The exact positive-dimensional coordinate statement used as input
by this interoperability module. No supplier module is imported. -/
def CoordinateBrunnMinkowski : Prop :=
  ∀ {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)},
    A.Nonempty → MeasurableSet A → B.Nonempty → MeasurableSet B → MeasurableSet (A + B) →
      volume A ^ ((d : ℝ) + 1)⁻¹ + volume B ^ ((d : ℝ) + 1)⁻¹ ≤
        volume (A + B) ^ ((d : ℝ) + 1)⁻¹

/-- Remove the positive root in the equal-volume instance and compute
the cancelling half-dilation factor, in extended nonnegative reals. -/
private theorem half_dilate_bound (d : ℕ) {V W : ℝ≥0∞}
    (bound : V ^ ((d : ℝ) + 1)⁻¹ + V ^ ((d : ℝ) + 1)⁻¹ ≤ W ^ ((d : ℝ) + 1)⁻¹) :
    V ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1)) * W := by
  let q : ℝ := ((d : ℝ) + 1)⁻¹
  let c := ENNReal.ofReal ((1 / 2 : ℝ) ^ (d + 1))
  have dPositive : 0 < (d : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) zero_lt_one
  have qPositive : 0 < q := inv_pos.mpr dPositive
  have exponent : (↑(d + 1) : ℝ) * q = 1 := by
    dsimp only [q]
    rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ dPositive.ne']
  have twoRoot : ((2 : ℝ≥0∞) ^ (d + 1)) ^ q = 2 := by
    rw [← ENNReal.rpow_natCast_mul, exponent, ENNReal.rpow_one]
  have comparison : (2 : ℝ≥0∞) ^ (d + 1) * V ≤ W := by
    apply (ENNReal.rpow_le_rpow_iff qPositive).mp
    rw [ENNReal.mul_rpow_of_nonneg _ _ qPositive.le, twoRoot, two_mul]
    exact bound
  have halfTwo : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
    calc
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (2 : ℝ) := by rw [ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * 2) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = _ := by norm_num
  have cancelled : c * (2 : ℝ≥0∞) ^ (d + 1) = 1 := by
    dsimp only [c]
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← mul_pow, halfTwo, one_pow]
  calc
    V = (c * (2 : ℝ≥0∞) ^ (d + 1)) * V := by rw [cancelled, one_mul]
    _ = c * ((2 : ℝ≥0∞) ^ (d + 1) * V) := mul_assoc _ _ _
    _ ≤ c * W := mul_le_mul_of_nonneg_left comparison zero_le

/-- The supplier implies the equal-volume midpoint difference estimate
in product Lebesgue measure in each positive dimension. -/
theorem coordinate_midpointDifference (supplier : CoordinateBrunnMinkowski) (d : ℕ) :
    MidpointDifferenceVolumeBound (volume : Measure (Fin (d + 1) → ℝ)) := by
  intro B compact _
  by_cases nonempty : B.Nonempty
  · have reflected : (-1 : ℝ) • B = -B := by
      rw [← Set.image_smul]
      simp only [neg_one_smul, Set.image_neg_eq_neg]
    have equalVolume : volume (-B) = volume B := by
      rw [← reflected, Measure.addHaar_smul volume (-1 : ℝ) B]
      simp only [abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul]
    have rootBound := supplier nonempty compact.isClosed.measurableSet nonempty.neg
      compact.neg.isClosed.measurableSet (compact.add compact.neg).isClosed.measurableSet
    rw [equalVolume] at rootBound
    rw [sub_eq_add_neg, Measure.addHaar_smul_of_nonneg volume (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      Module.finrank_fin_fun]
    exact half_dilate_bound d rootBound
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty, measure_empty]
    exact zero_le

section HaarCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The property transfers through linear coordinates to any Haar
normalization, because the pushed-forward Haar measure differs only by
a constant scalar and the two summands are transported together. -/
theorem midpointDifference_of_haar_coordinates (e : E ≃L[ℝ] F)
    (ν : Measure E) [ν.IsAddHaarMeasure] (μ : Measure F) [μ.IsAddHaarMeasure]
    (coordinate : MidpointDifferenceVolumeBound μ) : MidpointDifferenceVolumeBound ν := by
  let pushed := ν.map e
  let _ : pushed.IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  have scaled : pushed = addHaarScalarFactor pushed μ • μ := isAddLeftInvariant_eq_smul pushed μ
  have imageMeasure (A : Set E) : pushed (e '' A) = ν A := by
    change (ν.map e) (e '' A) = ν A
    have embedding : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [embedding.map_apply ν, Set.preimage_image_eq _ e.injective]
  intro B compact convex
  have coordinateBound := coordinate (e '' B) (compact.image e.continuous)
    (convex.linear_image e.toLinearMap)
  have imageDifference : e '' ((1 / 2 : ℝ) • (B - B)) = (1 / 2 : ℝ) • (e '' B - e '' B) := by
    rw [image_smul_set e, Set.image_sub e]
  have weighted : pushed (e '' B) ≤ pushed ((1 / 2 : ℝ) • (e '' B - e '' B)) := by
    rw [scaled, Measure.smul_apply, Measure.smul_apply]
    exact smul_le_smul_of_nonneg_left coordinateBound zero_le
  simpa only [← imageDifference, imageMeasure] using weighted

end HaarCoordinates

section AllDimensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- The zero-dimensional case never calls the positive-dimensional
supplier: every point of a set is already a midpoint difference in the
subsingleton ambient space. -/
theorem midpointDifference_of_finrank_zero (ν : Measure E) (dimZero : Module.finrank ℝ E = 0) :
    MidpointDifferenceVolumeBound ν := by
  let _ : Subsingleton E := Module.finrank_zero_iff.mp dimZero
  intro B _ _
  apply measure_mono
  intro x inside
  exact Set.mem_smul_set.mpr
    ⟨x - x, Set.mem_sub.mpr ⟨x, inside, x, inside, rfl⟩, Subsingleton.elim _ _⟩

/-- Any finite-dimensional real normed space with any additive Haar
measure, including dimension zero, satisfies the desired instance if
the published coordinate theorem is supplied. -/
theorem midpointDifference_of_coordinate (supplier : CoordinateBrunnMinkowski)
    (ν : Measure E) [ν.IsAddHaarMeasure] : MidpointDifferenceVolumeBound ν := by
  cases dimension : Module.finrank ℝ E with
  | zero => exact midpointDifference_of_finrank_zero ν dimension
  | succ d =>
    let e : E ≃L[ℝ] (Fin (d + 1) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [dimension, Module.finrank_fin_fun])
    exact midpointDifference_of_haar_coordinates e ν volume (coordinate_midpointDifference supplier d)

end AllDimensions

/-- The exact section-Haar input to the R193 volume chain. -/
theorem uniformMidpointDifference_of_coordinate (supplier : CoordinateBrunnMinkowski) (n : ℕ) :
    UniformMidpointDifference n := by
  intro H f ν haar
  let _ : ν.IsAddHaarMeasure := haar
  exact midpointDifference_of_coordinate supplier ν

#print axioms coordinate_midpointDifference
#print axioms midpointDifference_of_haar_coordinates
#print axioms midpointDifference_of_finrank_zero
#print axioms uniformMidpointDifference_of_coordinate

end KiwiLean.R193MidpointInterop
