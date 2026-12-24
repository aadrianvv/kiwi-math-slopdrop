import KiwiLean.R192.ProjectiveWitnessBoxes
import KiwiLean.R192.PooledBandMatrixLaw
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# R192 §2: a positive cylinder in the actual pooled stable sampler

Use band 0 of the common geometric partition. Its jump interval
is [1,bandBase r), of strictly positive Gamma-normalized mass.
Require the Poisson count in that band to equal n+1 and its first
n+1 independent marks to be in the projective witness box.
This is a finite, positive-probability cylinder under the
actual uncolored sampler; it does not rely on a density
postulate about infinitely many pooled jumps.
-/

set_option autoImplicit false

namespace KiwiLean.R192.PooledWitnessCylinder

open MeasureTheory ProbabilityTheory Set Classical
open R192.FiniteMarkedPoisson R192.PositiveStableLaw
open R192.StableGeometricBands R192.StableBandCoupling
open R192.PooledBandMatrixLaw R192.MarkedIntensityTransport
open R192.StrictGeometricPair R192.ProjectiveWitnessBoxes
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A]

private theorem jump_band_zero_pos {α r : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) :
    0 < jumpMeasure α (band (bandBase r) 0) := by
  let J := band (bandBase r) 0
  let ρ := fun t : ℝ => ENNReal.ofReal ((α / Real.Gamma (1 - α)) * t ^ (-1 - α))
  have Jm : MeasurableSet J := measurableSet_band _ _
  have positiveJ : J ⊆ Ioi (0 : ℝ) :=
    band_subset_positive (zero_lt_one.trans (bandBase_gt_one hr)) 0
  have vJ : 0 < volume J := by
    have eq : J = Ico (1 : ℝ) (bandBase r) := by simp [J, band]
    rw [eq, Real.volume_Ico, ENNReal.ofReal_pos]
    exact sub_pos.mpr (bandBase_gt_one hr)
  have mρ : Measurable ρ :=
    ((measurable_id.pow_const (-1 - α)).const_mul (α / Real.Gamma (1 - α))).ennreal_ofReal
  have ρpositive (t) (ht : t ∈ J) : 0 < ρ t := ENNReal.ofReal_pos.mpr
    (mul_pos (div_pos hα (Real.Gamma_pos_of_pos (sub_pos.mpr hα₁)))
      (Real.rpow_pos_of_pos (positiveJ ht) _))
  change 0 < (volume.restrict (Ioi (0 : ℝ))).withDensity ρ J
  rw [withDensity_apply ρ Jm, lintegral_pos_iff_support mρ]
  have bandMass : 0 < ((volume.restrict (Ioi (0 : ℝ))).restrict J) J := by
    rw [Measure.restrict_apply Jm, inter_self, Measure.restrict_apply Jm, inter_eq_left.mpr positiveJ]
    exact vJ
  exact bandMass.trans_le (measure_mono (fun t ht => (ρpositive t ht).ne'))

omit [Nonempty A] in
/-- Positive mark mass in a neighborhood is retained by the
actual finite intensity on band 0. -/
theorem pooled_band_box_pos (ν : Measure A) [IsFiniteMeasure ν]
    {α r : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r)
    {U : Set A} (mU : MeasurableSet U) (posU : 0 < ν U) :
    0 < pooledBandIntensity ν α hr 0 (band (bandBase r) 0 ×ˢ U) := by
  have subset : band (bandBase r) 0 ×ˢ U ⊆ markedBand (bandBase r) 0 :=
    Set.prod_mono Subset.rfl (Set.subset_univ U)
  rw [pooledBandIntensity, Measure.smul_apply, smul_eq_mul, bandIntensity,
    Measure.restrict_apply ((measurableSet_band _ _).prod mU), inter_eq_left.mpr subset,
    Measure.prod_prod]
  refine ENNReal.mul_pos_iff.mpr ⟨zero_lt_one.trans_le (le_add_of_nonneg_right bot_le), ?_⟩
  exact ENNReal.mul_pos_iff.mpr ⟨jump_band_zero_pos hα hα₁ hr, posU⟩

private theorem normalize_pos {E : Type*} [MeasurableSpace E] [Nonempty E]
    (Λ : Measure E) [IsFiniteMeasure Λ] {U : Set E} (pos : 0 < Λ U) :
    0 < MarkedIntensityTransport.normalize Λ U := by
  have hΛ : Λ Set.univ ≠ 0 := (pos.trans_le (measure_mono (subset_univ _))).ne'
  rw [MarkedIntensityTransport.normalize, ite_eq_right hΛ, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.2 (measure_ne_top _ _), pos⟩

private theorem poisson_count_pos {rate : ℝ≥0} (prate : 0 < rate) (m : ℕ) :
    0 < poissonMeasure rate {m} := by
  have h := poissonMeasure_real_singleton_pos m prate
  exact (ENNReal.toReal_pos_iff.mp h).1

/-- The precise event in one row: the requested count, and one
specified box for each of its actual counted places. -/
def rowBox {E : Type*} {m : ℕ} (U : Fin m → Set E) : Set (ℕ × (ℕ → E)) :=
  ({m} : Set ℕ) ×ˢ ((Finset.range m : Set ℕ).pi (fun j =>
    if h : j < m then U ⟨j,h⟩ else Set.univ))

theorem rowBox_measurable {E : Type*} [MeasurableSpace E] {m : ℕ}
    {U : Fin m → Set E} (meas : ∀ j, MeasurableSet (U j)) : MeasurableSet (rowBox U) := by
  apply (measurableSet_singleton m).prod
  apply MeasurableSet.pi (Finset.range m).countable_toSet
  intro j hj
  have small : j < m := Finset.mem_range.mp hj
  simpa only [dite_eq_left small] using meas ⟨j,small⟩

theorem rowBox_count {E : Type*} {m : ℕ} {U : Fin m → Set E}
    {z : ℕ × (ℕ → E)} (h : z ∈ rowBox U) : z.1 = m := h.1

theorem rowBox_mark {E : Type*} {m : ℕ} {U : Fin m → Set E}
    {z : ℕ × (ℕ → E)} (h : z ∈ rowBox U) (j : Fin m) : z.2 j.val ∈ U j := by
  have mark := h.2 j.val (Finset.mem_range.mpr j.isLt)
  simpa only [dite_eq_left j.isLt] using mark

theorem rowBox_pos {E : Type*} [MeasurableSpace E] (m : ℕ) (rate : ℝ≥0) (prate : 0 < rate)
    (ρ : Measure E) [IsProbabilityMeasure ρ] (U : Fin m → Set E)
    (meas : ∀ j, MeasurableSet (U j)) (mass : ∀ j, 0 < ρ (U j)) :
    0 < sampleLaw rate ρ (rowBox U) := by
  unfold sampleLaw rowBox
  rw [Measure.prod_prod, marksLaw, Measure.infinitePi_pi]
  · refine ENNReal.mul_pos_iff.mpr ⟨poisson_count_pos prate m, ?_⟩
    refine bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))
    have small := Finset.mem_range.mp hj
    simpa only [dite_eq_left small] using (mass ⟨j,small⟩).ne'
  · intro j hj
    have small : j < m := Finset.mem_range.mp hj
    simpa only [dite_eq_left small] using meas ⟨j,small⟩

/-- The row event has positive probability under the real pooled
product, without replacing its geometric bands or mark law. -/
theorem pooled_band_zero_box_pos {m : ℕ}
    (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (oneIndex : Fin m)
    (U : Fin m → Set A) (meas : ∀ j, MeasurableSet (U j)) (mass : ∀ j, 0 < ν (U j)) :
    0 < pooledSampler ν α hr {z | z 0 ∈ rowBox (fun j => band (bandBase r) 0 ×ˢ U j)} := by
  let Λ := pooledBandIntensity ν α hr 0
  let boxes j := band (bandBase r) 0 ×ˢ U j
  have mBox (j) : MeasurableSet (boxes j) := (measurableSet_band _ _).prod (meas j)
  have hBox (j) : 0 < Λ (boxes j) := pooled_band_box_pos ν hα hα₁ hr (meas j) (mass j)
  have positive : 0 < Λ Set.univ := (hBox oneIndex).trans_le (measure_mono (subset_univ _))
  have pRate : 0 < (Λ Set.univ).toNNReal :=
    ENNReal.toNNReal_pos positive.ne' (measure_ne_top _ _)
  have rowMass := rowBox_pos m (Λ Set.univ).toNNReal pRate (MarkedIntensityTransport.normalize Λ) boxes mBox
    (fun j => normalize_pos Λ (hBox j))
  have mapRow : (pooledSampler ν α hr).map (fun z => z (0 : ℤ)) =
      sampleLaw (Λ Set.univ).toNNReal (MarkedIntensityTransport.normalize Λ) :=
    Measure.infinitePi_map_eval (fun k =>
      sampleLaw ((pooledBandIntensity ν α hr k) Set.univ).toNNReal
        (MarkedIntensityTransport.normalize (pooledBandIntensity ν α hr k))) 0
  change 0 < pooledSampler ν α hr ((fun z => z (0 : ℤ)) ⁻¹' rowBox boxes)
  rw [← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (rowBox_measurable mBox), mapRow]
  exact rowMass

/-- There are n+1 actual counted positive jumps on pairwise
different lines with positive uncolored probability. -/
theorem positive_separated_band_marks [TopologicalSpace A] [OpensMeasurableSpace A]
    {n : ℕ} (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r)
    (dir : A → Fin n → ℝ) (dc : ∀ k, Continuous (fun u => dir u k)) (nonzero : ∀ u, dir u ≠ 0)
    (noCover : ¬ CoveredByLines (dir '' ν.support) n) :
    0 < pooledSampler ν α hr {z |
      (∀ j : Fin (n+1), j.val < (z 0).1 ∧ 0 < ((z 0).2 j.val).1) ∧
        ¬ CoveredByLines (Set.range (fun j : Fin (n+1) => dir ((z 0).2 j.val).2)) n} := by
  obtain ⟨U, openMass, separate⟩ := exists_support_boxes ν dir dc nonzero noCover
  have rowMass := pooled_band_zero_box_pos ν hα hα₁ hr (0 : Fin (n+1)) U
    (fun j => (openMass j).1.measurableSet) (fun j => (openMass j).2)
  refine rowMass.trans_le (measure_mono (fun z hz => ?_))
  have inRow : z 0 ∈ rowBox (fun j => band (bandBase r) 0 ×ˢ U j) := hz
  have members (j : Fin (n+1)) :
      (z 0).2 j.val ∈ band (bandBase r) 0 ×ˢ U j := rowBox_mark inRow j
  refine ⟨fun j => ⟨?_, ?_⟩, separate (fun j => ((z 0).2 j.val).2) (fun j => (members j).2)⟩
  · rw [rowBox_count inRow]
    exact j.isLt
  · exact band_subset_positive (zero_lt_one.trans (bandBase_gt_one hr)) 0 (members j).1

end
end KiwiLean.R192.PooledWitnessCylinder
