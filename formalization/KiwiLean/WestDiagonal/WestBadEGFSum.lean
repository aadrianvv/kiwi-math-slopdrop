import KiwiLean.WestDiagonal.WestProfileWordPartition
import KiwiLean.WestDiagonal.WestEncodedGapSeries
import KiwiLean.WestDiagonal.WestOuterWeighted

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R

private theorem westBadWordsFinset_toFinset (n : Nat) :
    westBadWordsFinset n = (westBadWords n (n-4)).toFinset := by
  ext w
  simp [westBadWordsFinset,westBadWords,westWords_range_iff,mem_westPermutations]

theorem westSumToFinset {α : Type*} [DecidableEq α] {β : Type*}
    [AddCommMonoid β] {l : List α} (h : l.Nodup) (f : α → β) :
    (∑ a ∈ l.toFinset, f a) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),List.map_cons,List.sum_cons,ih hl]

theorem westBadWordsFinset_sum (n : Nat) :
    (∑ w ∈ westBadWordsFinset n, westWeightFrom none w) =
      eulerianDescentPoly n - westDescentPoly n (n-4) := by
  have H : (westBadWords n (n-4)).Nodup := (nodup_westPermutations n).filter _
  rw [westBadWordsFinset_toFinset,westSumToFinset H]
  change westBadPoly n (n-4) = _
  rw [← westDescent_add_bad,add_sub_cancel_left]

theorem westProfileLanguage_weight (n : Nat) (hn : 8≤n)
    {q : List Nat × Array (Option Nat)} (hq : q∈westProfileIndex) :
    (∑ w ∈ westProfileLanguage n q, westWeightFrom none w) =
      westGapConvolutions (westGapFunctions none q.1 q.2.toList) (n-8) := by
  obtain ⟨o,p⟩ := q
  obtain ⟨ho,hp⟩ := westProfileIndex_mem.mp hq
  have hL : p.toList.length = (o.map (westMarkDecode n)).length+1 := by
    have H := profileLeafStates_size hp
    simp [H,westMarkerWords_length ho]
  have hM : ∀ m ∈ o.map (westMarkDecode n), westMarkApartSet (some m) (westOrdinaryAlphabet n) := by
    intro m hm a ha b hb
    injection hb with hb
    subst b
    exact westActualMarkers_apart hn ((westMarkerWords_decoded hn ho).mem_iff.mp hm) ha
  change (∑ w ∈ westGappedWords (o.map (westMarkDecode n)) p.toList (westOrdinaryAlphabet n),
    westWeightFrom none w) = _
  rw [westGappedWords_count hL (by simp [westMarkApartSet]) hM,westLabelledGaps_eq]
  have H : westGapFunctions none (o.map (westMarkDecode n)) p.toList =
      westGapFunctions none o p.toList :=
    westGapFunctions_decode n hn none o p.toList
  rw [H]
  simp [westOrdinaryAlphabet,List.toFinset_card_of_nodup List.nodup_range']

theorem westBadEGF_profile_sum :
    westBadEGF = ∑ q ∈ westProfileIndex, westEncodedProfileSeries q := by
  apply PowerSeries.ext
  intro j
  unfold westBadEGF
  rw [westEGF_coeff,map_sum]
  have Hj : (j+8)-4 = j+4 := by omega
  rw [← Hj,← westBadWordsFinset_sum (j+8),westBadWords_sum_split (by omega : 8≤j+8),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [westProfileLanguage_weight (j+8) (by omega) hq,westEncodedProfileSeries,
    ← westGapConvolutions_EGF,westEGF_coeff]
  simp

#print axioms westBadEGF_profile_sum
end KiwiLean.Wave56_7
