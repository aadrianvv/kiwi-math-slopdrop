module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Euclidean norm bound for a sheared Gram–Schmidt flag

The primal column and dual row have complementary triangular support.
Termwise expansion of the product of squared norms uses only ratios
with the earlier index in the numerator, as in the proof's §5.
-/

namespace KiwiLean.R189.ShearedNormProduct

open scoped BigOperators

theorem coordinate_norm_product_le {n : ℕ} (i : Fin n)
    (g : Fin n → ℝ) (W V : Fin n → Fin n → ℝ) {c η : ℝ}
    (gPos : ∀ j, 0 < g j) (cNonneg : 0 ≤ c) (etaNonneg : 0 ≤ η)
    (wUpper : ∀ a b, b < a → W a b = 0)
    (vUpper : ∀ a b, b < a → V a b = 0)
    (wBound : ∀ a b, |W a b| ≤ c) (vBound : ∀ a b, |V a b| ≤ c)
    (ratioBound : ∀ a b, a ≤ b → g a / g b ≤ η) :
    ‖(WithLp.toLp 2 fun a => g a * W a i : EuclideanSpace ℝ (Fin n))‖ *
      ‖(WithLp.toLp 2 fun b => V i b / g b : EuclideanSpace ℝ (Fin n))‖ ≤
      (n : ℝ) * c^2 * η := by
  let p (a : Fin n) := g a * W a i
  let q (b : Fin n) := V i b / g b
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 p
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  change ‖x‖ * ‖y‖ ≤ _
  have term (a b : Fin n) : |p a * q b| ≤ c^2 * η := by
    by_cases ai : a ≤ i
    · by_cases ib : i ≤ b
      · calc
          |p a * q b| = (|W a i| * |V i b|) * (g a / g b) := by
            dsimp only [p, q]
            rw [abs_mul, abs_mul, abs_div, abs_of_pos (gPos a), abs_of_pos (gPos b)]
            ring
          _ ≤ c^2 * η := by
            apply mul_le_mul _ (ratioBound a b (ai.trans ib)) (div_nonneg (gPos a).le (gPos b).le) (pow_nonneg cNonneg _)
            simpa [pow_two] using mul_le_mul (wBound a i) (vBound i b) (abs_nonneg _) cNonneg
      · simp only [q, vUpper i b (lt_of_not_ge ib), zero_div, mul_zero, abs_zero]
        positivity
    · simp only [p, wUpper a i (lt_of_not_ge ai), mul_zero, zero_mul, abs_zero]
      positivity
  have terms : ∀ a b : Fin n, (p a)^2 * (q b)^2 ≤ (c^2*η)^2 := by
    intro a b
    have h := pow_le_pow_left₀ (abs_nonneg _) (term a b) 2
    simpa only [sq_abs, mul_pow] using h
  have hsq : (‖x‖ * ‖y‖)^2 ≤ ((n:ℝ)*c^2*η)^2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_mul_sum]
    calc
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, (c^2*η)^2 := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        exact terms a b
      _ = ((n:ℝ)*c^2*η)^2 := by simp; ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

end KiwiLean.R189.ShearedNormProduct
