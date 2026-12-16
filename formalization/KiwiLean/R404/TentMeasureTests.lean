import KiwiLean.R404.TentFubini
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local tent integrals determine compactly supported Lipschitz tests
for finite measures. Thus tentative density identification in a
window can be performed at the level of the actual weak law. -/

open Filter MeasureTheory Set Function
open scoped Topology

namespace KiwiLean.R404

theorem integral_tentAverage_error (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) {L : NNReal} {φ : ℝ → ℝ}
    (lip : LipschitzWith L φ) (hc : HasCompactSupport φ) :
    |(∫ x, tentAverage r φ x ∂μ) - ∫ x, φ x ∂μ| ≤ (L : ℝ)*r*μ.real univ := by
  have intφ : Integrable φ μ := lip.continuous.integrable_of_hasCompactSupport hc
  have strong := tentAverage_stronglyMeasurable (r := r) lip.continuous
  have ie : Integrable (fun x => tentAverage r φ x - φ x) μ :=
    (integrable_const ((L : ℝ)*r)).mono' (strong.sub lip.continuous.stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using tentAverage_error hr lip x))
  have ia : Integrable (tentAverage r φ) μ := by
    convert ie.add intφ using 1
    ext x; simp
  rw [← integral_sub ia intφ, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using tentAverage_error hr lip x))

theorem lipschitz_integral_eq_of_local_tents (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ → ℝ} {L : NNReal} (lip : LipschitzWith L φ) (hc : HasCompactSupport φ)
    (test : ∀ c ∈ Function.support φ, ∀ r, 0 < r → r ≤ δ →
      (∫ x, tent c r x ∂μ) = ∫ x, tent c r x ∂ν) :
    (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν := by
  by_contra hne
  let A := ∫ x, φ x ∂μ
  let B := ∫ x, φ x ∂ν
  let gap := |A-B|
  have hg : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  let C := (L : ℝ)*(μ.real univ + ν.real univ)
  have hc0 : 0 ≤ C := mul_nonneg L.coe_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  let r := min δ (gap/(2*(1+C)))
  have hr : 0 < r := lt_min hδ (div_pos hg (by positivity))
  have ravg : (∫ x, tentAverage r φ x ∂μ) = ∫ x, tentAverage r φ x ∂ν := by
    rw [tentAverage_measure_swap lip.continuous hc μ, tentAverage_measure_swap lip.continuous hc ν]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : y ∈ Function.support φ
    · simp only [tentKernel, integral_div, test y h r hr (min_le_left _ _)]
    · simp [Function.notMem_support.mp h]
  let Q := ∫ x, tentAverage r φ x ∂ν
  have p := integral_tentAverage_error μ hr lip hc
  have q := integral_tentAverage_error ν hr lip hc
  rw [ravg] at p
  have e : A-B = (A-Q)+(Q-B) := by ring
  have hsmall : gap ≤ r*C := by
    calc
      gap = |(A-Q)+(Q-B)| := by rw [← e]
      _ ≤ |A-Q| + |Q-B| := abs_add_le ..
      _ ≤ (L : ℝ)*r*μ.real univ + (L : ℝ)*r*ν.real univ :=
        add_le_add (by simpa only [abs_sub_comm A Q] using p) q
      _ = r*C := by dsimp [C]; ring
  have hval : r*C ≤ gap/2 := by
    calc
      _ ≤ (gap/(2*(1+C)))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hc0
      _ ≤ (gap/(2*(1+C)))*(1+C) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  linarith

#print axioms lipschitz_integral_eq_of_local_tents

end KiwiLean.R404
