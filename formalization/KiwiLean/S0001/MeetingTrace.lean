import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators Matrix
open Matrix

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal-coordinate Lyapunov trace identity. `D` need not be symmetric,
    but its symmetric part is the diagonal matrix with entries `s i`. -/
theorem lyapunov_trace_identity
    (s : ι → ℝ) (D C : Matrix ι ι ℝ)
    (hD : D + Dᵀ = diagonal s + diagonal s)
    (hC : Cᵀ = C) (hL : D * C + C * Dᵀ = 1) :
    2 * (∑ i, s i * ∑ j, (C i j)^2) = trace C := by
  have ht := congrArg (fun A : Matrix ι ι ℝ => trace (A * C)) hL
  simp only [add_mul, one_mul, trace_add] at ht
  rw [Matrix.trace_mul_comm (C * Dᵀ) C] at ht
  rw [← Matrix.mul_assoc] at ht
  rw [Matrix.trace_mul_comm (C * C) Dᵀ, ← Matrix.mul_assoc Dᵀ C C] at ht
  have hsum : trace (D * C * C) + trace (Dᵀ * C * C) =
      trace ((D + Dᵀ) * C * C) := by simp [add_mul, trace_add]
  rw [hsum, hD] at ht
  simp only [add_mul, trace_add] at ht
  have hd : trace (diagonal s * C * C) = ∑ i, s i * ∑ j, (C i j)^2 := by
    rw [Matrix.mul_assoc]
    unfold trace
    apply Finset.sum_congr rfl
    intro i hi
    change (diagonal s * (C * C)) i i = _
    rw [Matrix.diagonal_mul]
    congr 1
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : C j i = C i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hC
    rw [hc]
    ring
  rw [hd] at ht
  linarith

/-- The Hilbert--Schmidt estimate in positive diagonal coordinates (part of
    the collision estimate for the mean-zero additive reversibilization). -/
theorem lyapunov_trace_bound_diagonal
    (s : ι → ℝ) (D C : Matrix ι ι ℝ)
    (hs : ∀ i, 0 < s i)
    (hD : D + Dᵀ = diagonal s + diagonal s)
    (hC : Cᵀ = C) (hL : D * C + C * Dᵀ = 1) :
    trace C ≤ (∑ i, 1 / s i) / 2 := by
  have ht := lyapunov_trace_identity s D C hD hC hL
  let E : ℝ := ∑ i, s i * ∑ j, (C i j)^2
  let B : ℝ := ∑ i, 1 / s i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hs i).le
    (Finset.sum_nonneg fun j _ => sq_nonneg (C i j))
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hs i).le
  have hdiag : (∑ i, s i * (C i i)^2) ≤ E := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hs i).le
    exact Finset.single_le_sum (f := fun j => (C i j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hcs : (trace C)^2 ≤ (∑ i, s i * (C i i)^2) * B := by
    unfold trace B
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    · intro i hi
      exact mul_nonneg (hs i).le (sq_nonneg _)
    · intro i hi
      exact div_nonneg zero_le_one (hs i).le
    · intro i hi
      have hne := ne_of_gt (hs i)
      change (C i i)^2 ≤ _
      field_simp [hne]
      exact le_rfl
  have hsq : (trace C)^2 ≤ E * B := hcs.trans (mul_le_mul_of_nonneg_right hdiag hB)
  change 2 * E = trace C at ht
  change trace C ≤ B / 2
  by_contra hn
  have hn := lt_of_not_ge hn
  have hpos : 0 < E := by linarith
  nlinarith [mul_pos hpos (show 0 < 2 * trace C - B by linarith)]

end KiwiLean.S0001
