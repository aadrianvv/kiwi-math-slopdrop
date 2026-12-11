import KiwiLean.WestDiagonal.WestStandardize
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Range

namespace KiwiLean.Wave56_7

open Polynomial

noncomputable def westAlphabetPoly (s : List Nat) : Polynomial ℝ :=
  (s.permutations'.map (fun w => X ^ westDescents w)).sum

theorem westAlphabetPoly_perm {s t : List Nat} (h : s.Perm t) :
    westAlphabetPoly s = westAlphabetPoly t :=
  ((h.permutations').map _).sum_eq

def westRankLabel (s : List Nat) (k : Nat) : Nat := s[k-1]?.getD 0

theorem westRankLabel_map (s : List Nat) :
    (List.range' 1 s.length).map (westRankLabel s) = s := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [westRankLabel,List.getElem_map,List.getElem?_eq_getElem h₂]

theorem westRankLabel_lt {s : List Nat} (hs : s.SortedLT) {a b : Nat}
    (ha : a ∈ List.range' 1 s.length) (hb : b ∈ List.range' 1 s.length) :
    westRankLabel s b < westRankLabel s a ↔ b < a := by
  obtain ⟨ha₀,ha₁⟩ := List.mem_range'_1.mp ha
  obtain ⟨hb₀,hb₁⟩ := List.mem_range'_1.mp hb
  have ha₂ : a-1 < s.length := by omega
  have hb₂ : b-1 < s.length := by omega
  simp only [westRankLabel,List.getElem?_eq_getElem ha₂,List.getElem?_eq_getElem hb₂,Option.getD_some]
  rw [hs.getElem_lt_getElem_iff]
  omega

theorem westAlphabetPoly_sorted {s : List Nat} (hs : s.SortedLT) :
    westAlphabetPoly s = eulerianDescentPoly s.length := by
  conv_lhs => rw [← westRankLabel_map s]
  rw [westAlphabetPoly, ← List.map_permutations',List.map_map,eulerianDescentPoly,westPermutations]
  congr 1
  apply List.map_congr_left
  intro u hu
  have H := List.mem_permutations'.mp hu
  change X ^ westDescents (u.map (westRankLabel s)) = X ^ westDescents u
  congr 1
  exact westDescents_map_rel (fun a ha b hb => westRankLabel_lt hs (H.mem_iff.mp ha) (H.mem_iff.mp hb))

theorem westAlphabetPoly_eq {s : List Nat} (hs : s.Nodup) :
    westAlphabetPoly s = eulerianDescentPoly s.length := by
  let t := s.mergeSort (· ≤ ·)
  have Hp : t.Perm s := List.mergeSort_perm _ _
  have Ho : t.SortedLE := fun _ _ h => List.sortedLE_mergeSort h
  have Hn : t.Nodup := Hp.nodup_iff.mpr hs
  rw [← westAlphabetPoly_perm Hp,westAlphabetPoly_sorted (Ho.sortedLT_of_nodup Hn),Hp.length_eq]

#print axioms westAlphabetPoly_eq
end KiwiLean.Wave56_7
