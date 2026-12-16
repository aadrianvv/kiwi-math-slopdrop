import KiwiLean.R404.HistogramTests
import KiwiLean.R404.InterpolationError

/-! R404 §5: constant and affine volume-cell profiles give the
same limit against a bounded test when the next differences are bounded.
The difference on each cell is controlled by its mesh squared. -/

open MeasureTheory Set Finset

namespace KiwiLean.R404

theorem affine_cell_test {M C B L : ℝ} (hM : 0 < M)
    (j k : ℕ) (q : ℕ → ℝ) {φ : ℝ → ℝ} (cφ : Continuous φ)
    (bound : |scaled M C (j+1) q k| ≤ B)
    (φbound : ∀ x ∈ Icc ((k : ℝ)/M) (((k+1 : ℕ) : ℝ)/M), |φ x| ≤ L) :
    |(∫ x in ((k : ℝ)/M)..(((k+1 : ℕ) : ℝ)/M), gridCell M C j q k x * φ x) -
      (∫ x in ((k : ℝ)/M)..(((k+1 : ℕ) : ℝ)/M), scaled M C j q k * φ x)| ≤
        B * L / M^2 := by
  let a := (k : ℝ)/M
  let b := ((k+1 : ℕ) : ℝ)/M
  have wid : b-a = M⁻¹ := by dsimp [a,b]; rw [Nat.cast_succ]; ring
  have wp : 0 ≤ b-a := wid ▸ inv_nonneg.mpr hM.le
  have ab := sub_nonneg.mp wp
  have blank : Continuous (gridCell M C j q k) :=
    continuous_iff_continuousAt.mpr (fun x => (gridCell_hasDerivAt hM.ne' j k q x).continuousAt)
  have f1 : IntervalIntegrable (fun x => gridCell M C j q k x * φ x) volume a b :=
    (blank.mul cφ).intervalIntegrable a b
  have f0 : IntervalIntegrable (fun x => scaled M C j q k * φ x) volume a b :=
    (continuous_const.mul cφ).intervalIntegrable a b
  change |(∫ x in a..b, gridCell M C j q k x * φ x) -
    (∫ x in a..b, scaled M C j q k * φ x)| ≤ _
  rw [← intervalIntegral.integral_sub f1 f0, ← Real.norm_eq_abs]
  have C0 : 0 ≤ B := (abs_nonneg _).trans bound
  calc
    _ ≤ (M⁻¹ * B * L) * |b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le ab] at hx
      have xpos : 0 ≤ x-a := sub_nonneg.mpr hx.1.le
      have xle : x-a ≤ M⁻¹ := by rw [← wid]; linarith [hx.2]
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, ← gridCell_left hM.ne' j k q,
        gridCell_difference hM.ne', abs_mul, abs_of_nonneg xpos]
      exact mul_le_mul (mul_le_mul xle bound (abs_nonneg _) (inv_nonneg.mpr hM.le))
        (φbound x ⟨hx.1.le,hx.2⟩) (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hM.le) C0)
    _ = _ := by rw [abs_of_nonneg wp, wid]; ring

#print axioms affine_cell_test

end KiwiLean.R404
