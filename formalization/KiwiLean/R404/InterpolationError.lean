import KiwiLean.R404.GridCells
import KiwiLean.R404.FlooredVolumeGrid

/-! R404 §5: the linearly interpolated and floored profiles differ by
at most the mesh times the next local scaled-difference bound. -/

namespace KiwiLean.R404

noncomputable def flooredInterpolation (M C : ℝ) (j : ℕ) (q : ℕ → ℝ) (x : ℝ) : ℝ :=
  gridCell M C j q ⌊M*x⌋₊ x

theorem gridCell_difference {M C : ℝ} (hM : M ≠ 0) (j k : ℕ)
    (q : ℕ → ℝ) (x y : ℝ) :
    gridCell M C j q k y - gridCell M C j q k x =
      (y-x) * scaled M C (j+1) q k := by
  unfold gridCell
  rw [scaled_sub_eq hM]
  field_simp
  ring

theorem interpolation_error {M C B x : ℝ} (hM : 0 < M) (hx : 0 ≤ x)
    (j : ℕ) (q : ℕ → ℝ) (bound : |scaled M C (j+1) q ⌊M*x⌋₊| ≤ B) :
    |flooredInterpolation M C j q x - scaled M C j q ⌊M*x⌋₊| ≤ B * M⁻¹ := by
  let k := ⌊M*x⌋₊
  change |gridCell M C j q k x - scaled M C j q k| ≤ _
  rw [← gridCell_left hM.ne' j k q, gridCell_difference hM.ne', abs_mul, abs_sub_comm]
  have error : |(k : ℝ)/M - x| ≤ M⁻¹ := by
    simpa only [Real.norm_eq_abs] using floor_grid_error hM hx
  calc
    _ ≤ M⁻¹ * B := mul_le_mul error bound (abs_nonneg _) (inv_nonneg.mpr hM.le)
    _ = _ := mul_comm ..

#print axioms interpolation_error

end KiwiLean.R404
