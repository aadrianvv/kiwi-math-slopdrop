import KiwiLean.WestDiagonal.WestGaps

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))
local notation "z" => (PowerSeries.X : P)
local notation "Cps" => PowerSeries.C

theorem west_eulerian_one : eulerianDescentPoly 1 = 1 := by
  simp [eulerianDescentPoly,westPermutations,westDescents]
theorem west_eulerian_two : eulerianDescentPoly 2 = 1 + (X:R) := by
  have H : westPermutations 2 = [[1,2],[2,1]] := by decide
  unfold eulerianDescentPoly
  rw [H]
  norm_num [show westDescents [1,2] = 0 by decide,show westDescents [2,1] = 1 by decide]

/-- At most the first three gap lengths must be isolated;
larger gaps are all equivalent for the short witness tests. -/
def westGapAccept (c : Option Nat) (n : Nat) : Prop :=
  match c with
  | none => True
  | some k => min n 3 = k

noncomputable def westGapSeries (c : Option Nat) : P := by
  classical
  exact westWeightEGF (fun n => if westGapAccept c n then eulerianDescentPoly n else 0)

noncomputable def westQuadraticGap : P := 2*(1+x)*westHalfZ^2

private theorem westQuadraticGap_eq :
    westQuadraticGap = Cps (Polynomial.C (1/2 : ℝ) * (1 + Polynomial.X : R)) * z^2 := by
  unfold westQuadraticGap westHalfZ
  rw [← map_ofNat Cps,← map_one Cps,← map_add,← map_mul,mul_pow,← map_pow,
    ← mul_assoc,← map_mul]
  have hh : (2:R) * C (1/2 : ℝ)^2 = C (1/2 : ℝ) := by
    rw [← map_ofNat Polynomial.C,← map_pow,← map_mul]
    norm_num
  have he : (2:R) * (1+X) * C (1/2 : ℝ)^2 = C (1/2 : ℝ) * (1+X) := by
    rw [show (2:R) * (1+X) * C (1/2 : ℝ)^2 = (2 * C (1/2 : ℝ)^2) * (1+X) by ring,hh]
  rw [he]

theorem westGapSeries_none : westGapSeries none = A := by
  unfold westGapSeries westEulerianEGF
  simp [westGapAccept]

theorem westGapSeries_zero : westGapSeries (some 0) = 1 := by
  rw [← westWeightEGF_unit]
  unfold westGapSeries
  congr 1
  funext n
  cases n <;> simp [westGapAccept,west_eulerian_zero]

theorem westGapSeries_one : westGapSeries (some 1) = z := by
  apply PowerSeries.ext
  intro n
  unfold westGapSeries
  rw [westEGF_coeff,PowerSeries.coeff_X]
  by_cases hn : n=1
  · subst n
    simp [westGapAccept,west_eulerian_one]
  · have H : min n 3 ≠ 1 := by omega
    simp [westGapAccept,H,hn]

theorem westGapSeries_two : westGapSeries (some 2) = westQuadraticGap := by
  apply PowerSeries.ext
  intro n
  unfold westGapSeries
  rw [westEGF_coeff,westQuadraticGap_eq,PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n=2
  · subst n
    simp [westGapAccept,west_eulerian_two,Algebra.smul_def,Polynomial.algebraMap_eq]
  · have H : min n 3 ≠ 2 := by omega
    simp [westGapAccept,H,hn]

theorem westGapSeries_saturated : westGapSeries (some 3) = A - 1 - z - westQuadraticGap := by
  apply PowerSeries.ext
  intro n
  unfold westGapSeries westEulerianEGF
  rw [westEGF_coeff,map_sub,map_sub,map_sub,westEGF_coeff,PowerSeries.coeff_one,
    PowerSeries.coeff_X,westQuadraticGap_eq,PowerSeries.coeff_C_mul_X_pow]
  by_cases h : n < 3
  · interval_cases n <;> simp [westGapAccept,west_eulerian_zero,west_eulerian_one,
      west_eulerian_two,Algebra.smul_def,Polynomial.algebraMap_eq]
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : min n 3 = 3 := by omega
    simp [westGapAccept,h0,h1,h2,h3]

#print axioms westGapSeries_saturated
end KiwiLean.Wave56_7
