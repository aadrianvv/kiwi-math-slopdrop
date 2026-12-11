import KiwiLean.WestDiagonal.WestBadEGFSum
import KiwiLean.WestDiagonal.WestListSum
import KiwiLean.WestDiagonal.WestGapIndexed
import KiwiLean.WestDiagonal.WestActualByCount

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))
local notation "z" => (PowerSeries.X : P)
local notation "Q" => (1-x+x*A)
local notation "V" => westQuadraticGap
local notation "S" => (A-1-z-V)

theorem westEncodedProfileSeries_weight {o : List Nat} {p : Array (Option Nat)}
    (h : (o,p)∈westProfileIndex) :
    westEncodedProfileSeries (o,p) = westMonomial A Q S z V x (profileWeight o p) := by
  obtain ⟨ho,hp⟩ := westProfileIndex_mem.mp h
  rw [westEncodedProfileSeries_indexed (westMarkerWords_length ho) (by simpa using profileLeafStates_size hp)]
  exact (westProfileWeight_indexed o p
    (westWeightGap_valid_leaf hp (fun i a h => by by_cases H : i<9 <;> simp [H] at h))).symm

theorem westProfileIndex_sum {M : Type*} [AddCommMonoid M] (F : List Nat → Array (Option Nat) → M) :
    (∑ q ∈ westProfileIndex, F q.1 q.2) =
      (markerWords.map (fun ord =>
        ((profileLeafStates ord (Array.replicate 9 none) 10).map (F ord)).sum)).sum := by
  unfold westProfileIndex
  rw [Finset.sum_biUnion]
  · have H : markerWords.Nodup := by
      exact nodup_westPermutations 8
    rw [westSumToFinset H]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o ho
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    exact westSumToFinset (profileLeafStates_nodup _ _ _) _
  · intro o _ t _ hne
    refine Finset.disjoint_left.mpr ?_
    intro u hu ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,_,h⟩ := Finset.mem_image.mp ht
    exact hne ((Prod.mk.inj h).1.symm)

theorem westBadEGF_monomial_sum :
    westBadEGF = (allProfileLeaves.map (westMonomial A Q S z V x)).sum := by
  rw [westBadEGF_profile_sum]
  calc
    _ = ∑ q ∈ westProfileIndex, westMonomial A Q S z V x (profileWeight q.1 q.2) := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨o,p⟩ := q
      exact westEncodedProfileSeries_weight hq
    _ = _ := by
      rw [westProfileIndex_sum (fun o p => westMonomial A Q S z V x (profileWeight o p))]
      simp only [allProfileLeaves,List.map_flatMap,westSumFlatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro o ho
      rw [← profileLeafStates_weights,List.map_map]
      rfl

theorem zhangKitaevFormula_of_profile_tally
    (h : ∀ {K : Type} [CommRing K] (a q s t v u : K),
      (allProfileLeaves.map (westMonomial a q s t v u)).sum = countedProfilePolynomial a q s t v u) :
    ZhangKitaevFormula := by
  apply zhangKitaevFormula_of_bad_EGF
  rw [westBadEGF_monomial_sum,h]
  simp only [westHalfZ_twice,westQuadraticGap,sub_sub]

#print axioms zhangKitaevFormula_of_profile_tally
end KiwiLean.Wave56_7
