module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R402 §4: the determinant differential on mixed jets

Use independent matrix-entry variables and formal partial derivatives.
The operator annihilates every pullback along A ↦ Au. Its first-order
cross term with a power of a linear form is the manuscript's directional
derivative; its second term records the two derivatives of the form.
-/

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

namespace KiwiLean.R402.MixedJetDifferential

abbrev Binary (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev Parameters (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2 × Fin 2) K

noncomputable section

variable {K : Type*} [CommRing K]

local notation "a00" => ((0, 0) : Fin 2 × Fin 2)
local notation "a01" => ((0, 1) : Fin 2 × Fin 2)
local notation "a10" => ((1, 0) : Fin 2 × Fin 2)
local notation "a11" => ((1, 1) : Fin 2 × Fin 2)

/-- Coordinate i of the vector Au as a linear form in the matrix entries. -/
def rowLinear (u : Fin 2 → K) (i : Fin 2) : Parameters K :=
  C (u 0) * X (i, (0 : Fin 2)) + C (u 1) * X (i, (1 : Fin 2))

def pullback (u : Fin 2 → K) : Binary K →ₐ[K] Parameters K :=
  aeval (rowLinear u)

/-- The determinant of the 2×2 matrix of commuting partial derivatives. -/
def determinantDifferential : Module.End K (Parameters K) :=
  (pderiv a00).toLinearMap.comp (pderiv a11).toLinearMap -
    (pderiv a01).toLinearMap.comp (pderiv a10).toLinearMap

theorem determinant_apply (F : Parameters K) :
    determinantDifferential F = pderiv a00 (pderiv a11 F) -
      pderiv a01 (pderiv a10 F) := rfl

def matrixLinear (l : Fin 2 × Fin 2 → K) : Parameters K :=
  rowLinear (fun j => l (0, j)) 0 + rowLinear (fun j => l (1, j)) 1

def coefficientDet (l : Fin 2 × Fin 2 → K) : K :=
  l a00 * l a11 - l a01 * l a10

/-- Dependence on u and on the coefficients of the linear jet. -/
def transverseDirection (u : Fin 2 → K) (l : Fin 2 × Fin 2 → K) : Fin 2 → K :=
  ![u 0 * l a11 - u 1 * l a10, u 1 * l a00 - u 0 * l a01]

/-- For a finite root (1,t), a transverse linear form that is not a
linear combination of the two coordinates of Au gives a nonzero direction. -/
theorem transverseDirection_ne_zero (t : K) (l : Fin 2 × Fin 2 → K)
    (independent : ¬ ∃ a b : K, matrixLinear l =
      C a * rowLinear ![1, t] 0 + C b * rowLinear ![1, t] 1) :
    transverseDirection ![1, t] l ≠ 0 := by
  intro h
  have h0 : l a11 - t * l a10 = 0 := by
    simpa [transverseDirection] using congrFun h (0 : Fin 2)
  have h1 : t * l a00 - l a01 = 0 := by
    simpa [transverseDirection] using congrFun h (1 : Fin 2)
  have h01 : l a01 = t * l a00 := (sub_eq_zero.mp h1).symm
  have h11 : l a11 = t * l a10 := sub_eq_zero.mp h0
  apply independent
  refine ⟨l a00, l a10, ?_⟩
  simp only [matrixLinear, rowLinear, Matrix.cons_val_zero, Matrix.cons_val_one,
    h01, h11, map_one, one_mul, map_mul]
  ring

def directionalDifferential (v : Fin 2 → K) : Module.End K (Binary K) :=
  v 0 • (pderiv (0 : Fin 2)).toLinearMap + v 1 • (pderiv (1 : Fin 2)).toLinearMap

theorem directional_apply (v : Fin 2 → K) (Q : Binary K) :
    directionalDifferential v Q = C (v 0) * pderiv (0 : Fin 2) Q + C (v 1) * pderiv (1 : Fin 2) Q := by
  change v 0 • pderiv (0 : Fin 2) Q + v 1 • pderiv (1 : Fin 2) Q = _
  simp only [smul_eq_C_mul]

private theorem rowLinear_partial (u : Fin 2 → K) (i j a : Fin 2) :
    pderiv (i, j) (rowLinear u a) = if i = a then C (u j) else 0 := by
  by_cases h : i = a
  · subst a
    fin_cases j <;> simp [rowLinear]
  · fin_cases j <;> simp [rowLinear, h, Ne.symm h]

private theorem pullback_X (u : Fin 2 → K) (a : Fin 2) :
    pullback u (X a) = rowLinear u a := by simp [pullback]

private theorem pullback_C (u : Fin 2 → K) (c : K) :
    pullback u (C c) = C c := by simp [pullback]

/-- Chain rule for the actual two-row substitution in A. -/
theorem pullback_partial (u : Fin 2 → K) (i j : Fin 2) (Q : Binary K) :
    pderiv (i, j) (pullback u Q) = C (u j) * pullback u (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp only [map_add, hF, hG, mul_add]
  | mul_X F a hF =>
    simp only [map_mul, pderiv_mul, hF, pullback_X, rowLinear_partial,
      map_add, pderiv_X, Pi.single_apply]
    by_cases h : i = a
    · simp [h]
      ring
    · simp [h, Ne.symm h, mul_assoc]

theorem determinant_pullback (u : Fin 2 → K) (Q : Binary K) :
    determinantDifferential (pullback u Q) = 0 := by
  simp only [determinant_apply, pullback_partial, pderiv_C_mul]
  ring

/-- Second-order Leibniz rule, with the four mixed cross terms displayed. -/
theorem determinant_mul (F G : Parameters K) :
    determinantDifferential (F * G) =
      determinantDifferential F * G + F * determinantDifferential G +
      pderiv a00 F * pderiv a11 G + pderiv a11 F * pderiv a00 G -
      pderiv a01 F * pderiv a10 G - pderiv a10 F * pderiv a01 G := by
  simp only [determinant_apply, pderiv_mul, map_add]
  ring

theorem matrixLinear_partial (l : Fin 2 × Fin 2 → K) (i j : Fin 2) :
    pderiv (i, j) (matrixLinear l) = C (l (i, j)) := by
  fin_cases i <;> simp [matrixLinear, rowLinear_partial]

private theorem partial_matrixLinear_pow (l : Fin 2 × Fin 2 → K) (i j : Fin 2) (r : ℕ) :
    pderiv (i, j) (matrixLinear l ^ r) =
      (r : Parameters K) * matrixLinear l ^ (r - 1) * C (l (i, j)) := by
  rw [pderiv_pow, matrixLinear_partial]

theorem determinant_matrixLinear_pow (l : Fin 2 × Fin 2 → K) (r : ℕ) :
    determinantDifferential (matrixLinear l ^ r) =
      (r : Parameters K) * ((r - 1 : ℕ) : Parameters K) *
        matrixLinear l ^ (r - 2) * C (coefficientDet l) := by
  simp only [determinant_apply, partial_matrixLinear_pow, pderiv_mul, pderiv_C,
    Derivation.map_natCast, zero_mul, mul_zero, zero_add, add_zero,
    coefficientDet, map_sub, map_mul]
  rw [show r - 1 - 1 = r - 2 by omega]
  ring

/-- The manuscript's exact one-step determinant formula, using truncated Nat
exponents: for r=1 the second coefficient is zero. -/
theorem determinant_mixed_power (u : Fin 2 → K) (l : Fin 2 × Fin 2 → K)
    (Q : Binary K) (r : ℕ) :
    determinantDifferential (pullback u Q * matrixLinear l ^ r) =
      (r : K) •
        (pullback u (directionalDifferential (transverseDirection u l) Q) * matrixLinear l ^ (r - 1)) +
      ((r : K) * ((r - 1 : ℕ) : K) * coefficientDet l) •
        (pullback u Q * matrixLinear l ^ (r - 2)) := by
  simp only [determinant_mul, determinant_pullback, determinant_matrixLinear_pow,
    partial_matrixLinear_pow, pullback_partial, directional_apply, map_add, map_mul, pullback_C,
    smul_eq_C_mul, map_natCast, map_sub, coefficientDet, transverseDirection,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  ring

/-- All mixed layers of smaller jet order disappear at this determinant power. -/
theorem determinant_power_kills (u : Fin 2 → K) (l : Fin 2 × Fin 2 → K)
    (Q : Binary K) {r s : ℕ} (smaller : r < s) :
    (determinantDifferential ^ s) (pullback u Q * matrixLinear l ^ r) = 0 := by
  induction s generalizing r Q with
  | zero => omega
  | succ s ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases r with
    | zero => simp [determinant_pullback]
    | succ r =>
      rw [determinant_mixed_power, map_add, LinearMap.map_smul, LinearMap.map_smul]
      rw [ih _ (by omega : r + 1 - 1 < s), ih _ (by omega : r + 1 - 2 < s)]
      simp

/-- Equation (9) after exactly r determinant applications: the rth derivative
in the transverse direction, with the factor r factorial. -/
theorem determinant_power_exact (u : Fin 2 → K) (l : Fin 2 × Fin 2 → K)
    (Q : Binary K) (r : ℕ) :
    (determinantDifferential ^ r) (pullback u Q * matrixLinear l ^ r) =
      (r.factorial : K) • pullback u ((directionalDifferential (transverseDirection u l) ^ r) Q) := by
  induction r generalizing Q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply, determinant_mixed_power, map_add,
      LinearMap.map_smul, LinearMap.map_smul, Nat.succ_sub_one, ih]
    by_cases empty : r = 0
    · subst r
      simp
    · have smaller : r + 1 - 2 < r := by omega
      rw [determinant_power_kills u l Q smaller, smul_zero, add_zero, smul_smul,
        Nat.factorial_succ, Nat.cast_mul, pow_succ, Module.End.mul_apply]

end

end KiwiLean.R402.MixedJetDifferential
