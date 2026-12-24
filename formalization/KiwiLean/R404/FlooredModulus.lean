import KiwiLean.R404.FlooredVolumeGrid

/-! R404 §5: mesh-uniform modulus for the floored scaled differences
on a compact positive volume window. -/

namespace KiwiLean.R404

theorem floored_grid_modulus {M C B x y : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hx : 0 ≤ x) (hxy : x ≤ y) (j : ℕ) (q : ℕ → ℝ)
    (bound : ∀ k, ⌊M*x⌋₊ ≤ k → k < ⌊M*y⌋₊ → |scaled M C (j+1) q k| ≤ B) :
    |scaled M C j q ⌊M*y⌋₊ - scaled M C j q ⌊M*x⌋₊| ≤
      B * (y - x + M⁻¹) := by
  let m := ⌊M*x⌋₊
  let n := ⌊M*y⌋₊
  have hm : m ≤ n := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hM.le)
  have eql : m + (n-m) = n := by omega
  have step : ((n-m : ℕ) : ℝ) / M = (n : ℝ) / M - (m : ℝ) / M := by
    rw [Nat.cast_sub hm, sub_div]
  have small (i : ℕ) (hi : i ∈ Finset.range (n-m)) :
      |scaled M C (j+1) q (m+i)| ≤ B := by
    have hh := Finset.mem_range.mp hi
    apply bound
    · change m ≤ m+i
      omega
    · change m+i < n
      omega
  have lip := scaled_grid_lipschitz hM j m (n-m) q small
  rw [eql, mul_div_assoc, step] at lip
  have hy : 0 ≤ y := hx.trans hxy
  have yn : (n : ℝ) / M ≤ y := (div_le_iff₀ hM).2
    (by simpa only [mul_comm y M] using Nat.floor_le (mul_nonneg hM.le hy))
  have mx : x - (m : ℝ) / M ≤ M⁻¹ := by
    have hh := neg_le_abs ((m : ℝ) / M - x)
    have error := floor_grid_error hM hx
    rw [Real.norm_eq_abs] at error
    rw [neg_sub] at hh
    exact hh.trans error
  exact lip.trans (mul_le_mul_of_nonneg_left (by linarith) hB)

#print axioms floored_grid_modulus

end KiwiLean.R404
