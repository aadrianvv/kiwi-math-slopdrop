import KiwiLean.WestDiagonal.WestEncodedGapSeries
import KiwiLean.WestDiagonal.WestProfileLeaves

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))
local notation "z" => (PowerSeries.X : P)
local notation "Q" => (1-x+x*A)
local notation "V" => westQuadraticGap
local notation "S" => (A-1-z-V)

def westMonomial {K : Type*} [CommMonoid K] (a q s zz v xx : K) :
    ProfileWeight → K
  | (i,j,k,l,m,d) => a^i*q^j*s^k*zz^l*v^m*xx^d

def westWeightStep (l r : Option Nat) (c : Option Nat) : ProfileWeight → ProfileWeight
  | (i,j,k,u,v,d) =>
    let d0 := westEmptyBoundary l r
    let d1 := westNonemptyBoundary l r
    match c with
    | none => if d1 = d0 then (i+1,j,k,u,v,d+d0) else (i,j+1,k,u,v,d+d0)
    | some 0 => (i,j,k,u,v,d+d0)
    | some 1 => (i,j,k,u+1,v,d+d1)
    | some 2 => (i,j,k,u,v+1,d+d1)
    | some (_+3) => (i,j,k+1,u,v,d+d1)

theorem westWeightStep_series (l r : Option Nat) (c : Option Nat) (t : ProfileWeight)
    (hc : ∀ a, c=some a → a≤3) :
    westMonomial A Q S z V x (westWeightStep l r c t) =
      westMonomial A Q S z V x t * westWeightEGF (westWeightGap l r c) := by
  obtain ⟨i,j,k,u,v,d⟩ := t
  cases c with
  | none =>
    rw [westWeightGap_none]
    by_cases H : westNonemptyBoundary l r = westEmptyBoundary l r
    · simp [westWeightStep,westMonomial,H,pow_add]
      ring
    · simp [westWeightStep,westMonomial,H,pow_add]
      ring
  | some a =>
    have H := hc a rfl
    interval_cases a
    · rw [westWeightGap_fixed,westGapSeries_zero]
      simp [westWeightStep,westMonomial,pow_add,mul_assoc]
    · rw [westWeightGap_fixed,westGapSeries_one]
      simp [westWeightStep,westMonomial,pow_add]
      ring
    · rw [westWeightGap_fixed,westGapSeries_two]
      simp [westWeightStep,westMonomial,pow_add]
      ring
    · rw [westWeightGap_fixed,westGapSeries_saturated]
      simp [westWeightStep,westMonomial,pow_add]
      ring

theorem westWeightGap_valid_leaf {o : List Nat} {p q : Array (Option Nat)} {k : Nat}
    (h : q∈profileLeafStates o p k)
    (hP : ∀ (i a : Nat), p[i]?.join=some a → a≤3) :
    ∀ (i a : Nat), q[i]?.join=some a → a≤3 := by
  induction k generalizing p with
  | zero => simp [profileLeafStates] at h
  | succ k ih =>
    cases hB : profileBad o p with
    | ok b =>
      cases b
      · simp [profileLeafStates,hB] at h
      · simp [profileLeafStates,hB] at h
        simpa [h] using hP
    | error i =>
      simp only [profileLeafStates,hB,List.mem_flatMap,List.mem_range] at h
      obtain ⟨j,hj,hq⟩ := h
      apply ih hq
      intro r a ha
      by_cases hri : i=r
      · subst r
        by_cases H : i<p.size
        · have e : j=a := by
            simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt H] using ha
          omega
        · have hZ : (p.setIfInBounds i (some j))[i]?=none := by
            simpa using H
          simp [hZ] at ha
      · apply hP r
        simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne hri] using ha

theorem westProfileWeight_fold (o : List Nat) (p : Array (Option Nat)) (is : List Nat)
    (t : ProfileWeight) (hV : ∀ (j a : Nat), p[j]?.join=some a → a≤3) :
    westMonomial A Q S z V x (is.foldl (fun t j => westWeightStep
      (if j>0 then o[j-1]? else none) o[j]? p[j]?.join t) t) =
      westMonomial A Q S z V x t *
        (is.map (fun j => westWeightEGF (westWeightGap
          (if j>0 then o[j-1]? else none) o[j]? p[j]?.join))).prod := by
  induction is generalizing t with
  | nil => simp
  | cons j is ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,ih]
    rw [westWeightStep_series _ _ _ _ (hV j)]
    ring

theorem westProfileWeight_indexed (o : List Nat) (p : Array (Option Nat))
    (hV : ∀ (j a : Nat), p[j]?.join=some a → a≤3) :
    westMonomial A Q S z V x (profileWeight o p) =
      ((List.range 9).map (fun j => westWeightEGF (westWeightGap
        (if j>0 then o[j-1]? else none) o[j]? p[j]?.join))).prod := by
  unfold profileWeight
  change westMonomial A Q S z V x ((List.range 9).foldl (fun t j => westWeightStep
    (if j>0 then o[j-1]? else none) o[j]? p[j]?.join t) (0,0,0,0,0,0)) = _
  rw [westProfileWeight_fold _ _ _ _ hV]
  simp [westMonomial]

#print axioms westProfileWeight_indexed
end KiwiLean.Wave56_7
