import KiwiLean.S0012.GaltonWatson
import Mathlib.Probability.Independence.Integration

/-! Freshness at the *selected* terminal cone, including the annealed weighted
form needed for randomized choices among equally short routes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.S0012

def mask (S : Set Address) (T : Tree) : Tree := by
  classical
  exact fun w => if w ∈ S then T w else 0

theorem mask_agrees (S : Set Address) (T : Tree) :
    Set.EqOn (mask S T) T S := by
  intro w hw; simp [mask,hw]

theorem measurable_mask (S : Set Address) : Measurable[coords S] (mask S) := by
  classical
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree => fun w => if w ∈ S then T w else 0) _ ≤ _
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro w; by_cases hw : w ∈ S
  · simpa [hw] using (measurable_coordOn hw).comap_le
  · simp [hw]

theorem measurable_of_reads_only {β : Type*} [MeasurableSpace β] {S : Set Address}
    {f : Tree → β} (hf : Measurable f)
    (hread : ∀ T U, Set.EqOn T U S → f T = f U) : Measurable[coords S] f := by
  have he : f = f ∘ mask S := funext (fun T => (hread _ _ (mask_agrees S T)).symm)
  rw [he]; exact hf.comp (measurable_mask S)

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem weighted_fresh_forest (v : Address) {a : Tree → ℝ≥0∞}
    (ha : Measurable[coords (strictDesc v)ᶜ] a) {f : (ℕ → Tree) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, a T * f (forest v T) ∂gw ν =
      (∫⁻ T, a T ∂gw ν) * ∫⁻ X, f X ∂Measure.infinitePi (fun _ : ℕ => gw ν) := by
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (f := a) (g := fun T => f (forest v T))
    (coords_le _) (coords_le _) (coords_independent ν disjoint_compl_left) ha
    (hf.comp (forest_measurable_desc v)),
    (forest_preserving ν v).lintegral_comp hf]

/-- A randomly selected finite vertex may be chosen with subprobabilities,
provided its selection weights do not read *its own* strict descendants.
No hypothesis about what was read in the other children is needed. -/
theorem weighted_stopping_forest {a : Address → Tree → ℝ≥0∞}
    (ha : ∀ v, Measurable[coords (strictDesc v)ᶜ] (a v))
    {f : (ℕ → Tree) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, ∑' v, a v T * f (forest v T) ∂gw ν =
      (∫⁻ T, ∑' v, a v T ∂gw ν) * ∫⁻ X, f X ∂Measure.infinitePi (fun _ : ℕ => gw ν) := by
  have ham v : Measurable (a v) := (ha v).mono (coords_le _) le_rfl
  rw [lintegral_tsum (f := fun v T => a v T * f (forest v T)) (fun v => ((ham v).mul (hf.comp (measurable_forest v))).aemeasurable),
      lintegral_tsum (fun v => (ham v).aemeasurable)]
  simp_rw [weighted_fresh_forest ν _ (ha _) hf]
  rw [ENNReal.tsum_mul_right]

#print axioms KiwiLean.S0012.weighted_stopping_forest
end KiwiLean.S0012
