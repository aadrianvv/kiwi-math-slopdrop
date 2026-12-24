import KiwiLean.R404.InterpolationError
import Mathlib.Analysis.SpecificLimits.Normed

/-! R404 §5: remove the interpolation in a converging volume-grid
profile. The difference is bounded by the vanishing mesh. -/

open Filter
open scoped Topology

namespace KiwiLean.R404

theorem floored_limit_of_interpolated_limit {x L B : ℝ} (hx : 0 ≤ x)
    (j : ℕ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop)
    (bound : ∀ᶠ i in atTop, |scaled (M i) (C i) (j+1) (q i) ⌊M i*x⌋₊| ≤ B)
    (lim : Tendsto (fun i => flooredInterpolation (M i) (C i) j (q i) x) atTop (𝓝 L)) :
    Tendsto (fun i => scaled (M i) (C i) j (q i) ⌊M i*x⌋₊) atTop (𝓝 L) := by
  let I (i : ℕ) := flooredInterpolation (M i) (C i) j (q i) x
  let V (i : ℕ) := scaled (M i) (C i) j (q i) ⌊M i*x⌋₊
  have inv : Tendsto (fun i => (M i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp diverges
  have error : Tendsto (fun i => B*(M i)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using inv.const_mul B
  have small : Tendsto (fun i => I i - V i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ error
    filter_upwards [bound] with i hi
    simpa only [I, V, Real.norm_eq_abs] using interpolation_error (hM i) hx j (q i) hi
  have ll : Tendsto I atTop (𝓝 L) := lim
  have eq : (fun i => I i - (I i - V i)) = V := by
    funext i
    ring
  simpa only [sub_zero, eq] using ll.sub small

#print axioms floored_limit_of_interpolated_limit

end KiwiLean.R404
