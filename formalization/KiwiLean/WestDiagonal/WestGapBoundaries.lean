import KiwiLean.WestDiagonal.WestGapsFactors
import KiwiLean.WestDiagonal.WestDescentBlocks

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))

def westEmptyBoundary (l r : Option Nat) : Nat :=
  match l,r with
  | some a,some b => descentBit a b
  | _,_ => 0

def westNonemptyBoundary (l r : Option Nat) : Nat :=
  (if l.any (3 < ·) then 1 else 0) + (if r.any (· ≤ 3) then 1 else 0)

theorem westBoundary_delta (l r : Option Nat) :
    westNonemptyBoundary l r = westEmptyBoundary l r ∨
    westNonemptyBoundary l r = westEmptyBoundary l r + 1 := by
  cases l with
  | none =>
    cases r with
    | none => decide
    | some b => by_cases H : b ≤ 3 <;> simp [westEmptyBoundary,westNonemptyBoundary,H]
  | some a =>
    cases r with
    | none => by_cases H : 3 < a <;> simp [westEmptyBoundary,westNonemptyBoundary,H]
    | some b =>
      by_cases Ha : 3 < a <;> by_cases Hb : b ≤ 3 <;> by_cases H : b < a <;>
        simp [westEmptyBoundary,westNonemptyBoundary,descentBit,Ha,Hb,H] <;> omega

noncomputable def westWeightGap (l r : Option Nat) (c : Option Nat) (n : Nat) : R := by
  classical
  exact if westGapAccept c n then
    (X:R) ^ (if n=0 then westEmptyBoundary l r else westNonemptyBoundary l r) * eulerianDescentPoly n
    else 0

theorem westWeightGap_none (l r : Option Nat) :
    westWeightEGF (westWeightGap l r none) =
      x^westEmptyBoundary l r *
        (if westNonemptyBoundary l r = westEmptyBoundary l r then A else 1-x+x*A) := by
  obtain H | H := westBoundary_delta l r
  · rw [ite_eq_left H]
    apply PowerSeries.ext
    intro n
    rw [← map_pow,PowerSeries.coeff_C_mul,westEGF_coeff,westEulerianEGF,westEGF_coeff]
    by_cases hn : n=0 <;> simp [westWeightGap,westGapAccept,hn,H,Algebra.smul_def,mul_left_comm]
  · have H' : westNonemptyBoundary l r ≠ westEmptyBoundary l r := by omega
    rw [ite_eq_right H',westEulerianRightEGF]
    apply PowerSeries.ext
    intro n
    rw [← map_pow,PowerSeries.coeff_C_mul,westEGF_coeff,westEGF_coeff]
    by_cases hn : n=0
    · simp [westWeightGap,westGapAccept,westBoundaryFactor,hn,Algebra.smul_def]
    · simp only [westWeightGap,westGapAccept,westBoundaryFactor,hn,ite_true,ite_false,
        Algebra.smul_def,H,pow_succ]
      ring

theorem westWeightGap_fixed (l r : Option Nat) (k : Nat) :
    westWeightEGF (westWeightGap l r (some k)) =
      x^(if k=0 then westEmptyBoundary l r else westNonemptyBoundary l r) *
        westGapSeries (some k) := by
  apply PowerSeries.ext
  intro n
  unfold westGapSeries
  rw [← map_pow,PowerSeries.coeff_C_mul,westEGF_coeff,westEGF_coeff]
  by_cases hn : min n 3 = k
  · have he : n=0 ↔ k=0 := by omega
    simp [westWeightGap,westGapAccept,hn,he,Algebra.smul_def,mul_left_comm]
  · simp [westWeightGap,westGapAccept,hn]

#print axioms westWeightGap_none
#print axioms westWeightGap_fixed
end KiwiLean.Wave56_7
