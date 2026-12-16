import KiwiLean.R404.ScaledLimitDerivative
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-! R404 §5: use the actual volume index ⌊v M⌋, with mesh M⁻¹.
Only the probabilistic inputs furnishing the respective nodal limits
and uniform higher-difference bounds are supplied. -/

open Filter
open scoped Topology

namespace KiwiLean.R404

theorem floor_grid_error {M v : ℝ} (hM : 0 < M) (hv : 0 ≤ v) :
    ‖(⌊M*v⌋₊ : ℝ) / M - v‖ ≤ M⁻¹ := by
  have lower := Nat.floor_le (mul_nonneg hM.le hv)
  have upper := Nat.lt_floor_add_one (M*v)
  have lo : (⌊M*v⌋₊ : ℝ) / M ≤ v :=
    (div_le_iff₀ hM).2 (by simpa only [mul_comm v M] using lower)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr lo), neg_sub, ← one_div]
  apply (le_div_iff₀ hM).2
  rw [sub_mul, div_mul_cancel₀ _ hM.ne']
  linarith [show v*M < (⌊M*v⌋₊ : ℝ) + 1 by simpa only [mul_comm v M] using upper]

theorem floor_grid_tendsto {M : ℕ → ℝ} (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun i => (⌊M i*v⌋₊ : ℝ) / M i) atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => floor_grid_error (hM i) hv)
    (tendsto_inv_atTop_zero.comp diverges)

theorem hasDerivAt_of_floored_limits {F : ℝ → ℝ} {D x B r : ℝ}
    (hr : 0 < r) (hrx : r ≤ x) (hB : 0 ≤ B)
    (j : ℕ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (hM : ∀ i, 0 < M i) (diverges : Tendsto M atTop atTop)
    (current : ∀ y ∈ Metric.ball x r,
      Tendsto (fun i => scaled (M i) (C i) j (q i) ⌊M i*y⌋₊) atTop (𝓝 (F y)))
    (next : Tendsto (fun i => scaled (M i) (C i) (j+1) (q i) ⌊M i*x⌋₊) atTop (𝓝 D))
    (higher : ∀ y ∈ Metric.ball x r, ∀ᶠ i in atTop, ∀ k,
      min ⌊M i*x⌋₊ ⌊M i*y⌋₊ ≤ k → k < max ⌊M i*x⌋₊ ⌊M i*y⌋₊ →
        |scaled (M i) (C i) (j+2) (q i) k| ≤ B) :
    HasDerivAt F D x := by
  refine hasDerivAt_of_scaled_limits hr hB j M C q (fun i y => ⌊M i*y⌋₊)
    hM ?_ current next higher
  intro y hy
  have dist : |y-x| < r := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  exact floor_grid_tendsto hM diverges (by linarith [(abs_lt.mp dist).1])

#print axioms floor_grid_tendsto
#print axioms hasDerivAt_of_floored_limits

end KiwiLean.R404
