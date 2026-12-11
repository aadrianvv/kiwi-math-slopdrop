import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic

namespace KiwiLean.Wave56_7

open scoped BigOperators

def tallyPack (B : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x => B^x)).sum

def tallyCounts (m : Nat) (xs : List Nat) : List Nat :=
  (List.range m).map (fun i => xs.count i)

theorem tallyPack_eq_ofDigits (B m : Nat) (xs : List Nat) (hm : ∀ a∈xs,a<m) :
    tallyPack B xs = Nat.ofDigits B (tallyCounts m xs) := by
  rw [Nat.ofDigits_eq_sum_mapIdx]
  have E : (tallyCounts m xs).mapIdx (fun i a => a * B^i) =
      (List.range m).map (fun i => xs.count i * B^i) := by
    apply List.ext_getElem
    · simp [tallyCounts]
    · intro i h₁ h₂
      simp [tallyCounts]
  rw [E,← List.sum_toFinset (fun i => xs.count i * B^i) List.nodup_range]
  have Hsub : xs.toFinset ⊆ (List.range m).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_range.mpr (hm i (List.mem_toFinset.mp hi)))
  unfold tallyPack
  rw [Finset.sum_list_map_count]
  rw [Finset.sum_subset Hsub (by
    intro i _ h
    have H := List.count_eq_zero.mpr (fun hm => h (List.mem_toFinset.mpr hm))
    simp [H])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [nsmul_eq_mul]

theorem tallyPack_length_bound (B m : Nat) {xs ys : List Nat}
    (hB : 1<B) (hx : xs.length<B) (hy : ys.length<B)
    (hxm : ∀ a∈xs,a<m) (hym : ∀ a∈ys,a<m)
    (h : tallyPack B xs = tallyPack B ys) : xs.Perm ys := by
  have HC : tallyCounts m xs = tallyCounts m ys := by
    apply Nat.ofDigits_inj_of_len_eq hB (by simp [tallyCounts]) _ _
    · rwa [← tallyPack_eq_ofDigits B m xs hxm,← tallyPack_eq_ofDigits B m ys hym]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact lt_of_le_of_lt (List.count_le_length) hx
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact lt_of_le_of_lt (List.count_le_length) hy
  exact List.perm_iff_count.mpr (fun a => by
    by_cases H : a<m
    · have hJ : a<(List.range m).length := by simpa using H
      simpa [tallyCounts,List.getElem?_map,List.getElem?_eq_getElem hJ] using
        congrArg (fun l : List Nat => l[a]?.getD 0) HC
    · exact (List.count_eq_zero.mpr (fun ha => H (hxm _ ha))).trans
        (List.count_eq_zero.mpr (fun ha => H (hym _ ha))).symm)

#print axioms tallyPack_length_bound
end KiwiLean.Wave56_7
