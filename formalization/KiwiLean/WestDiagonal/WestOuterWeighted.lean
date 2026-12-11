import KiwiLean.WestDiagonal.WestOuterLayer

namespace KiwiLean.Wave56_7
open Polynomial

def westBadWords (n k : ℕ) : List (List ℕ) :=
  (westPermutations n).filter (fun w => decide ((westStackSort^[k]) w ≠ List.range' 1 n))

noncomputable def westBadPoly (n k : ℕ) : Polynomial ℝ :=
  ((westBadWords n k).map (fun w => X ^ westDescents w)).sum

theorem westDescent_add_bad (n k : ℕ) :
    westDescentPoly n k + westBadPoly n k = eulerianDescentPoly n := by
  let p (w : List ℕ) := decide ((westStackSort^[k]) w = List.range' 1 n)
  have H := (List.filter_append_perm p (westPermutations n)).map
    (fun w => (X : Polynomial ℝ) ^ westDescents w)
  have Hs := H.sum_eq
  simpa [westDescentPoly,westBadPoly,westSortableWords,westBadWords,eulerianDescentPoly,p] using Hs

theorem range_outer_perm (m : ℕ) :
    (List.range' 2 m ++ [m+2,1]).Perm (List.range' 1 (m+2)) := by
  have E : List.range' 1 (m+2) = 1 :: List.range' 2 (m+1) := rfl
  have F : List.range' 2 (m+1) = List.range' 2 m ++ [m+2] := by
    rw [List.range'_concat]
    simp [Nat.add_comm]
  rw [E,F]
  have H : ((List.range' 2 m ++ [m+2]) ++ [1]).Perm
      (1 :: (List.range' 2 m ++ [m+2])) := by
    simpa only [List.append_nil] using
      List.perm_middle (l₁:=List.range' 2 m ++ [m+2]) (l₂:=[]) (a:=1)
  simpa only [List.append_assoc,List.singleton_append,List.nil_append] using H

theorem outer_bad_words_perm {m : ℕ} (hm : 1 ≤ m) :
    (westBadWords (m+2) m).Perm
      (((List.range' 2 m).permutations').map (fun w => w ++ [m+2,1])) := by
  have HN : (westBadWords (m+2) m).Nodup := (nodup_westPermutations _).filter _
  have HN' : (((List.range' 2 m).permutations').map (fun w => w ++ [m+2,1])).Nodup :=
    ((List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ List.nodup_range')).map (fun _ _ h => List.append_cancel_right h)
  apply (List.perm_ext_iff_of_nodup HN HN').mpr
  intro w
  simp only [westBadWords,List.mem_filter,decide_eq_true_eq, mem_westPermutations,List.mem_map]
  constructor
  · rintro ⟨hP,hB⟩
    have H := (west_outer_failure_iff (by omega : 3 ≤ m+2) hP).mp
      (by simpa only [Nat.add_sub_cancel] using hB)
    obtain ⟨l,rfl⟩ := H
    exact ⟨l,List.mem_permutations'.mpr ((List.perm_append_right_iff [m+2,1]).mp (hP.trans (range_outer_perm m).symm)),rfl⟩
  · rintro ⟨l,hl,rfl⟩
    have hP := ((List.mem_permutations'.mp hl).append_right [m+2,1]).trans (range_outer_perm m)
    refine ⟨hP,?_⟩
    simpa only [Nat.add_sub_cancel] using
      (west_outer_failure_iff (by omega : 3 ≤ m+2) hP).mpr ⟨l,rfl⟩

theorem outer_weighted {m : ℕ} (hm : 1 ≤ m) :
    westBadPoly (m+2) m = X * eulerianDescentPoly m := by
  have HP := ((outer_bad_words_perm hm).map (fun w => (X : Polynomial ℝ)^westDescents w)).sum_eq
  unfold westBadPoly
  rw [HP,List.map_map]
  have hw (w : List ℕ) (hw : w ∈ (List.range' 2 m).permutations') :
      (X : Polynomial ℝ)^westDescents (w++[m+2,1]) =
        X * X^westDescents w := by
    have hperm := List.mem_permutations'.mp hw
    have H (a : ℕ) (ha : a ∈ w) : a ≤ m+2 := by
      have hh := List.mem_range'_1.mp (hperm.mem_iff.mp ha)
      omega
    rw [westDescents_append_peak _ H (by omega),pow_succ']
  have he : (((List.range' 2 m).permutations').map
      (fun w => (X : Polynomial ℝ)^westDescents (w++[m+2,1]))).sum =
        (((List.range' 2 m).permutations').map
          (fun w => X * X^westDescents w)).sum :=
    congrArg List.sum (List.map_congr_left hw)
  change (((List.range' 2 m).permutations').map (fun w => (X : Polynomial ℝ)^westDescents (w++[m+2,1]))).sum = X * eulerianDescentPoly m
  rw [he]
  have hshift : (List.range' 2 m).permutations' =
      (westPermutations m).map (List.map (1+·)) := by
    rw [westPermutations,List.map_permutations',List.map_add_range']
  rw [hshift,List.map_map]
  change ((westPermutations m).map (fun w => X * X^westDescents (w.map (1+·)))).sum = _
  simp only [westDescents_map_mono (1+·) (fun a b h => Nat.add_lt_add_left h 1)]
  unfold eulerianDescentPoly
  generalize westPermutations m = V
  induction V <;> simp [mul_add, *]

/-- First diagonal identity, on the actual descent-generating polynomial. -/
theorem west_n_minus_two_formula {n : ℕ} (hn : 3 ≤ n) :
    westDescentPoly n (n-2) = eulerianDescentPoly n - X * eulerianDescentPoly (n-2) := by
  let m := n-2
  have hM : n = m+2 := by dsimp [m]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  rw [hM,Nat.add_sub_cancel]
  exact eq_sub_of_add_eq (by rw [← outer_weighted hm,westDescent_add_bad])

#print axioms west_n_minus_two_formula
end KiwiLean.Wave56_7
