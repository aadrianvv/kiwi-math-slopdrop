import KiwiLean.S0001.CutGreenGap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-! Orthonormalized stationary-mass matrices. Shift the constant subspace by
its rank-one orthogonal projection to work on the whole finite-dimensional
matrix space, avoiding a choice of basis for mean-zero functions. -/

open scoped BigOperators Matrix
open Matrix Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def orthLap (w : V → ℝ) (a : V → V → ℝ) : Matrix V V ℝ := fun x z ↦
  ((if x = z then ∑ j, a x j else 0) - a x z) / (Real.sqrt (w x) * Real.sqrt (w z))

def constantProjection (w : V → ℝ) : Matrix V V ℝ := fun x z ↦
  Real.sqrt (w x) * Real.sqrt (w z)

def orthGreen (w : V → ℝ) (h : V → V → ℝ) : Matrix V V ℝ := fun x z ↦
  Real.sqrt (w x) * greenKernel w h x z * Real.sqrt (w z)

def orthVec (w f : V → ℝ) : V → ℝ := fun x ↦ Real.sqrt (w x) * f x

lemma orthLap_action (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (f : V → ℝ) (x : V) :
    (orthLap w a *ᵥ orthVec w f) x = fullL a f x / Real.sqrt (w x) := by
  classical
  unfold Matrix.mulVec dotProduct orthLap orthVec fullL
  have he : (∑ z, (((if x = z then ∑ j, a x j else 0) - a x z) /
      (Real.sqrt (w x) * Real.sqrt (w z))) * (Real.sqrt (w z) * f z)) =
      (∑ z, ((if x = z then ∑ j, a x j else 0) - a x z) * f z) / Real.sqrt (w x) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by
      have hnx := ne_of_gt (Real.sqrt_pos.mpr (hw x))
      have hnz := ne_of_gt (Real.sqrt_pos.mpr (hw z))
      field_simp [hnx, hnz]
  rw [he]
  congr 1
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  simp [ite_mul]

lemma orthLap_transpose (w : V → ℝ) (a : V → V → ℝ) (hb : balanced a) :
    (orthLap w a)ᵀ = orthLap w (fun x z ↦ a z x) := by
  ext x z
  rw [Matrix.transpose_apply]
  unfold orthLap
  by_cases hx : x = z
  · subst z
    simp [hb x]
  · have hzx : z ≠ x := Ne.symm hx
    simp [hx, hzx, mul_comm]

lemma orthLap_symmPart (w : V → ℝ) (a : V → V → ℝ) (hb : balanced a) :
    orthLap w a + (orthLap w a)ᵀ = orthLap w (symmetricPart a) + orthLap w (symmetricPart a) := by
  ext x z
  simp only [Matrix.add_apply, Matrix.transpose_apply]
  unfold orthLap symmetricPart
  by_cases hx : x = z
  · subst z
    simp only [↓reduceIte]
    simp_rw [add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← hb x]
    ring
  · have hzx : z ≠ x := Ne.symm hx
    simp only [hx, hzx, ↓reduceIte, zero_sub]
    rw [mul_comm (Real.sqrt (w z)) (Real.sqrt (w x))]
    ring

omit [Fintype V] [DecidableEq V] in
lemma constantProjection_transpose (w : V → ℝ) : (constantProjection w)ᵀ = constantProjection w := by
  ext x z
  rw [Matrix.transpose_apply]
  exact mul_comm _ _

omit [DecidableEq V] in
lemma constantProjection_idempotent (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) : constantProjection w * constantProjection w = constantProjection w := by
  ext x z
  simp only [Matrix.mul_apply, constantProjection]
  have he : (∑ j, Real.sqrt (w x) * Real.sqrt (w j) * (Real.sqrt (w j) * Real.sqrt (w z))) =
      Real.sqrt (w x) * Real.sqrt (w z) * ∑ j, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      calc
        _ = Real.sqrt (w x) * Real.sqrt (w z) * (Real.sqrt (w j))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hw j)]
  rw [he, hsum, mul_one]

omit [DecidableEq V] in
lemma constantProjection_trace (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x, w x = 1) : (constantProjection w).trace = 1 := by
  unfold Matrix.trace constantProjection
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change Real.sqrt (w j) * Real.sqrt (w j) = w j
    simpa [pow_two] using Real.sq_sqrt (hw j)

lemma orthLap_projection_zero (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x) :
    orthLap w a * constantProjection w = 0 := by
  ext x z
  rw [Matrix.mul_apply]
  change (∑ j, orthLap w a x j * (Real.sqrt (w j) * Real.sqrt (w z))) = 0
  change (orthLap w a *ᵥ orthVec w (fun _ ↦ Real.sqrt (w z))) x = 0
  rw [orthLap_action w a hw]
  simp [fullL]

lemma projection_orthLap_zero (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (hb : balanced a) : constantProjection w * orthLap w a = 0 := by
  have hh := congrArg Matrix.transpose (orthLap_projection_zero w (fun x z ↦ a z x) hw)
  rw [Matrix.transpose_mul, constantProjection_transpose, ← orthLap_transpose w a hb,
    Matrix.transpose_transpose, Matrix.transpose_zero] at hh
  exact hh

lemma orthGreen_transpose (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) : (orthGreen w h)ᵀ = orthGreen w h := by
  ext x z
  simp only [Matrix.transpose_apply, orthGreen, green_symmetric a w h hs hsum hd z x]
  ring

lemma orthGreen_projection_zero (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) :
    orthGreen w h * constantProjection w = 0 := by
  ext x z
  rw [Matrix.mul_apply]
  change (∑ j, (Real.sqrt (w x) * greenKernel w h x j * Real.sqrt (w j)) *
    (Real.sqrt (w j) * Real.sqrt (w z))) = 0
  have he : (∑ j, (Real.sqrt (w x) * greenKernel w h x j * Real.sqrt (w j)) *
      (Real.sqrt (w j) * Real.sqrt (w z))) =
      Real.sqrt (w x) * Real.sqrt (w z) * ∑ j, w j * greenKernel w h j x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [green_symmetric a w h hs hsum hd x j]
      calc
        _ = Real.sqrt (w x) * Real.sqrt (w z) * ((Real.sqrt (w j))^2 * greenKernel w h j x) := by ring
        _ = _ := by rw [Real.sq_sqrt (hw j)]
  rw [he, green_has_zero_mean w h x hsum, mul_zero]

lemma projection_orthGreen_zero (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) :
    constantProjection w * orthGreen w h = 0 := by
  have hh := congrArg Matrix.transpose (orthGreen_projection_zero w a h hw hs hsum hd)
  rw [Matrix.transpose_mul, constantProjection_transpose, orthGreen_transpose w a h hs hsum hd,
    Matrix.transpose_zero] at hh
  exact hh

lemma orthLap_mul_green (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) :
    orthLap w a * orthGreen w h = 1 - constantProjection w := by
  have hb : balanced a := fun x ↦ Finset.sum_congr rfl fun z _ ↦ hs x z
  ext x z
  rw [Matrix.mul_apply]
  have he : (∑ j, orthLap w a x j * orthGreen w h j z) =
      (orthLap w a *ᵥ orthVec w (fun j ↦ greenKernel w h j z * Real.sqrt (w z))) x := by
    unfold Matrix.mulVec dotProduct orthVec orthGreen
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he, orthLap_action w a hw]
  have he1 : fullL a (fun j ↦ greenKernel w h j z * Real.sqrt (w z)) x =
      fullL a (fun j ↦ greenKernel w h j z) x * Real.sqrt (w z) := by
    unfold fullL
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he1, green_poisson a w h hb hsum hd]
  have hnx := ne_of_gt (Real.sqrt_pos.mpr (hw x))
  rw [Matrix.sub_apply]
  by_cases hx : x = z
  · subst z
    simp only [cutDelta, ↓reduceIte, Matrix.one_apply_eq, constantProjection]
    field_simp [hnx]
    nlinarith [Real.sq_sqrt (hw x).le]
  · simp [cutDelta, hx, constantProjection]
    nth_rewrite 1 [← Real.sq_sqrt (hw x).le]
    field_simp [hnx]

lemma shifted_lap_inv (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (hd : ∀ y, dirichlet a w (h y) y) :
    (orthLap w a + constantProjection w)⁻¹ = orthGreen w h + constantProjection w := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, orthLap_mul_green w a h hw hs hsum hd,
    orthLap_projection_zero w a hw, projection_orthGreen_zero w a h (fun x ↦ (hw x).le) hs hsum hd,
    constantProjection_idempotent w (fun x ↦ (hw x).le) hsum]
  abel

omit [DecidableEq V] in
lemma orthGreen_trace (w : V → ℝ) (h : V → V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (orthGreen w h).trace = ∑ x, w x * greenKernel w h x x := by
  unfold Matrix.trace orthGreen
  exact Finset.sum_congr rfl fun x _ ↦ by
    change Real.sqrt (w x) * greenKernel w h x x * Real.sqrt (w x) = w x * greenKernel w h x x
    calc
      _ = (Real.sqrt (w x))^2 * greenKernel w h x x := by ring
      _ = _ := by rw [Real.sq_sqrt (hw x)]

/-- Shifted full-space inverse trace is at most H_s+1; the extra 1 is the
one-dimensional constant mode whose Gram integral is exactly 1/2. -/
theorem shifted_lap_inverse_trace (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y) :
    (orthLap w a + constantProjection w)⁻¹.trace ≤ H + 1 := by
  rw [shifted_lap_inv w a h hw hs hsum hd, Matrix.trace_add,
    orthGreen_trace w h (fun x ↦ (hw x).le), constantProjection_trace w (fun x ↦ (hw x).le) hsum]
  linarith [sum_green_trace_bound w h H (fun x ↦ (hw x).le) hsum h0 hH (fun y ↦ (hd y).1)]

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.shifted_lap_inverse_trace
