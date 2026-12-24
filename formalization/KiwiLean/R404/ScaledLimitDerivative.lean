import KiwiLean.R404.GridTaylor
import KiwiLean.R404.LimitDerivative

/-! R404 §5: on converging volume grids, the limit of each next scaled
difference is the derivative of the preceding limit, using only
pointwise nodal convergence and a uniform bound two orders higher.
This is the derivative-identification step, not the proof that the
percolation mass functions have these nodal limits. -/

open Filter
open scoped Topology

namespace KiwiLean.R404

theorem hasDerivAt_of_scaled_limits {F : ℝ → ℝ} {D x B r : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (j : ℕ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (idx : ℕ → ℝ → ℕ) (hM : ∀ i, 0 < M i)
    (mesh : ∀ y ∈ Metric.ball x r,
      Tendsto (fun i => (idx i y : ℝ) / M i) atTop (𝓝 y))
    (current : ∀ y ∈ Metric.ball x r,
      Tendsto (fun i => scaled (M i) (C i) j (q i) (idx i y)) atTop (𝓝 (F y)))
    (next : Tendsto (fun i => scaled (M i) (C i) (j+1) (q i) (idx i x)) atTop (𝓝 D))
    (higher : ∀ y ∈ Metric.ball x r, ∀ᶠ i in atTop, ∀ k,
      min (idx i x) (idx i y) ≤ k → k < max (idx i x) (idx i y) →
        |scaled (M i) (C i) (j+2) (q i) k| ≤ B) :
    HasDerivAt F D x := by
  apply hasDerivAt_of_mesh_remainders (B := 2 * B) hr
    (fun i y => (idx i y : ℝ) / M i) (fun i y => scaled (M i) (C i) j (q i) (idx i y))
    (fun i => scaled (M i) (C i) (j+1) (q i) (idx i x)) mesh current next
  intro y hy
  filter_upwards [higher y hy] with i hi
  simpa only [Real.norm_eq_abs, sq_abs] using
    scaled_grid_remainder (hM i) hB j (idx i x) (idx i y) (q i) hi

#print axioms hasDerivAt_of_scaled_limits

end KiwiLean.R404
