import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! First-order entropy correction for bounded changes in part counts. -/
namespace KiwiLean.P6b
open Filter Real
open scoped Topology
noncomputable section

/-- A perturbation of size O(1/n) leaves an o(1) remainder after
multiplying the first-order Taylor expansion by n. -/
theorem first_order_bounded {f : ℝ → ℝ} {a d K : ℝ} {x : ℕ → ℝ}
    (hd : HasDerivAt f d a) (hx : Tendsto x atTop (𝓝 a)) (hK : 0 < K)
    (bound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * |x n - a| ≤ K) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (f (x n) - f a - (x n - a) * d)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hpos : 0 < ε/(2*K) := by positivity
  have H := (hd.isLittleO.comp_tendsto hx).bound hpos
  filter_upwards [bound,H] with n hn h
  simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul] at h
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (n:ℝ)*(ε/(2*K)*|x n-a|) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = ε/(2*K)*((n:ℝ)*|x n-a|) := by ring
    _ ≤ ε/(2*K)*K := mul_le_mul_of_nonneg_left hn hpos.le
    _ = ε/2 := by field_simp
    _ < ε := by linarith

theorem hasDerivAt_xlogx {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log a + 1) a := by
  convert (hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne') using 1
  · rfl
  · simp only [id_eq,one_mul,mul_inv_cancel₀ ha.ne']

/-- The factor left by the floor operation has exponent
t δ log(b/a), rather than a constant independent of the rounding phase. -/
theorem floor_phase_exponent (t : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (δ x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ 1)
    (he : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (x n - a) = -δ n ∧
                           (n : ℝ) * (y n - b) = (t : ℝ) * δ n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((t : ℝ) * (x n * Real.log (x n) - a * Real.log a) +
        (y n * Real.log (y n) - b * Real.log b)) -
          (t : ℝ) * δ n * Real.log (b/a)) atTop (𝓝 0) := by
  have hbx : ∀ᶠ n : ℕ in atTop, (n : ℝ) * |x n - a| ≤ 1 := by
    filter_upwards [hδ,he] with n h hn
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n), ← abs_mul, hn.1, abs_neg, abs_of_nonneg h.1]
    exact h.2
  have hby : ∀ᶠ n : ℕ in atTop, (n : ℝ) * |y n - b| ≤ (t:ℝ)+1 := by
    filter_upwards [hδ,he] with n h hn
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n), ← abs_mul, hn.2,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1)]
    calc
      _ ≤ (t:ℝ)*1 := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
      _ ≤ (t:ℝ)+1 := by linarith
  have Hx := (first_order_bounded (hasDerivAt_xlogx ha) hx one_pos hbx).const_mul (t:ℝ)
  have Hy := first_order_bounded (hasDerivAt_xlogx hb) hy (by positivity) hby
  have H := Hx.add Hy
  rw [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [he] with n hn
  rw [Real.log_div hb.ne' ha.ne']
  linear_combination -(t:ℝ)*(Real.log a + 1)*hn.1 - (Real.log b + 1)*hn.2

#print axioms floor_phase_exponent
end
end KiwiLean.P6b
