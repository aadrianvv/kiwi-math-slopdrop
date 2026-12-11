import KiwiLean.WestDiagonal.WestEGFExtract
import KiwiLean.WestDiagonal.WestEGFDiff

namespace KiwiLean.Wave56_7

open Polynomial
set_option linter.unusedSimpArgs false
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))
local notation "z" => (PowerSeries.X : P)
local notation "Cps" => PowerSeries.C

noncomputable def westHalfZ : P := Cps (Polynomial.C (1/2 : ℝ)) * z

theorem westHalfZ_twice : 2 * westHalfZ = z := by
  unfold westHalfZ
  rw [← mul_assoc,← map_ofNat Cps,← map_mul,← map_ofNat Polynomial.C,← map_mul]
  norm_num

theorem westEGF_bridge
    (hD : westDeriv A = A * (1-x+x*A))
    (hCount : westBadEGF = countedProfilePolynomial A (1-x+x*A)
      (A-1-2*westHalfZ-2*(1+x)*westHalfZ^2)
      (2*westHalfZ) (2*(1+x)*westHalfZ^2) x) :
    Cps (6 : R) * westBadEGF = westFormulaEGF := by
  have E := countedProfilePolynomial_eq A westHalfZ x
  have H := west_eulerian_derivatives A (Polynomial.X : R) hD
  rw [hCount,map_ofNat]
  rw [E,← H.1,← H.2.1,← H.2.2]
  unfold westFormulaEGF westEGFIndex westDeriv
  simp only [Derivation.leibniz,PowerSeries.derivative_X,PowerSeries.derivative_C,
    map_add,add_zero,zero_mul,one_mul, map_mul, map_sub, map_pow, map_ofNat]
  change _ = _
  have E₁ : PowerSeries.derivative ((PowerSeries.derivative^[4]) A) =
      (PowerSeries.derivative^[5]) A := (Function.iterate_succ_apply' (fun f : P => PowerSeries.derivative f) _ A).symm
  have E₂ : PowerSeries.derivative ((PowerSeries.derivative^[5]) A) =
      (PowerSeries.derivative^[6]) A := (Function.iterate_succ_apply' (fun f : P => PowerSeries.derivative f) _ A).symm
  have h8 : PowerSeries.derivative (8 : P) = 0 := by
    rw [← map_ofNat Cps]
    exact PowerSeries.derivative_C
  rw [E₁,E₂,← westHalfZ_twice,h8]
  simp only [map_one,mul_zero,add_zero,zero_mul,one_mul]
  ring

/-- The counting and Eulerian differential identities imply the
original Zhang–Kitaev formula on its 8-marker range. -/
theorem westFormula_of_profile_identity
    (hD : westDeriv A = A * (1-x+x*A))
    (hCount : westBadEGF = countedProfilePolynomial A (1-x+x*A)
      (A-1-2*westHalfZ-2*(1+x)*westHalfZ^2)
      (2*westHalfZ) (2*(1+x)*westHalfZ^2) x) :
    ∀ n : ℕ, 8 ≤ n →
      C (6 : ℝ) * westDescentPoly n (n - 4) =
      C (6 : ℝ) * eulerianDescentPoly n
        - C (26 : ℝ) * X * eulerianDescentPoly (n - 2)
        - C (15 * (n : ℝ) - 30) * X * (X+1) * eulerianDescentPoly (n - 3)
        - (C (3 * (n : ℝ)^2 - 12 * n + 10) * (X^3+X)
          + C (12 * (n : ℝ)^2 - 48 * n + 28) * X^2) * eulerianDescentPoly (n - 4) :=
  westFormula_extract (westEGF_bridge hD hCount)

#print axioms westFormula_of_profile_identity

end KiwiLean.Wave56_7
