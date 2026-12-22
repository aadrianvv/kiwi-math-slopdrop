import KiwiLean.S0001.MeetingTrace
import Mathlib.Analysis.Matrix.PosDef

open scoped BigOperators Matrix
open Matrix

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis-free Lyapunov trace bound: positive definite `S` is the
    symmetric part of `D`. No reversibility (symmetry of `D`) is assumed. -/
theorem lyapunov_trace_bound
    (S D C : Matrix ι ι ℝ) (hS : S.PosDef)
    (hD : D + Dᵀ = S + S) (hC : Cᵀ = C)
    (hL : D * C + C * Dᵀ = 1) :
    trace C ≤ trace S⁻¹ / 2 := by
  let U := star hS.1.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  let s := hS.1.eigenvalues
  have hFs : F S = diagonal s := by
    change Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hS.1.eigenvectorUnitary) S = _
    simpa using hS.1.conjStarAlgAut_star_eigenvectorUnitary
  have hFtrans : ∀ A : Matrix ι ι ℝ, F (Aᵀ) = (F A)ᵀ := by
    intro A
    have h := map_star F A
    change F Aᴴ = (F A)ᴴ at h
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  have hFD : F D + (F D)ᵀ = diagonal s + diagonal s := by
    rw [← hFtrans, ← map_add, hD, map_add, hFs]
  have hFC : (F C)ᵀ = F C := by rw [← hFtrans, hC]
  have hFL : F D * F C + F C * (F D)ᵀ = 1 := by
    rw [← hFtrans, ← map_mul, ← map_mul, ← map_add, hL, map_one]
  have htr : ∀ A : Matrix ι ι ℝ, trace (F A) = trace A := by
    intro A
    change trace ((U : Matrix ι ι ℝ) * A * star (U : Matrix ι ι ℝ)) = _
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have htrace := lyapunov_trace_bound_diagonal s (F D) (F C) (fun i => hS.eigenvalues_pos i) hFD hFC hFL
  rw [htr] at htrace
  have hSinv : F S⁻¹ = (F S)⁻¹ := by
    -- Matrix inverse is nonsingular inverse, and S is invertible.
    have hinv := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hprod := congrArg (fun A : Matrix ι ι ℝ => F A) hinv
    rw [map_mul, map_one] at hprod
    exact (Matrix.inv_eq_right_inv hprod).symm
  have hdiagInv : (diagonal s : Matrix ι ι ℝ)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
      exact mul_inv_cancel₀ (show s i ≠ 0 from ne_of_gt (hS.eigenvalues_pos i))
    · simp [hij]
  rw [hFs, hdiagInv] at hSinv
  have hsum : (∑ i, 1 / s i) = trace S⁻¹ := by
    rw [← htr S⁻¹, hSinv, Matrix.trace_diagonal]
    simp [one_div]
  rw [hsum] at htrace
  exact htrace

end KiwiLean.S0001
