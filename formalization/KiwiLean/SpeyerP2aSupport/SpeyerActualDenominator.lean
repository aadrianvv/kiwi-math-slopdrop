module

public import KiwiLean.SpeyerP2aSupport.SpeyerInsertionDenominator
public import KiwiLean.SpeyerP2aSupport.SpeyerMarkedCancellation

@[expose] public section

namespace KiwiLean.Speyer

theorem denom_ne_zero_of_nodup (L : List ℝ) (h : L.Nodup) : adjacentDenom L ≠ 0 := by
  induction L with
  | nil => simp [adjacentDenom]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacentDenom]
    | cons b ys =>
      obtain ⟨hb,hy⟩ := List.nodup_cons.mp h
      have hba : b ≠ a := fun h' => hb (by simp [h'])
      exact mul_ne_zero (sub_ne_zero.mpr hba) (ih hy)

theorem insertIdx_at_prefix {α : Type*} (L R : List α) (w : α) :
    (L++R).insertIdx L.length w = L++w::R := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.insertIdx_succ_cons,ih]

theorem getD_shifted (L : List ℝ) (i : ℕ) (hi : i < L.length) :
    L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD,hi]

/-- Every legal insertion has the exact reciprocal tangent-weight
factor used in the marked-element cancellation. -/
theorem actual_denominator_ratio (L : List ℝ) (hn : 0 < L.length) (hnd : L.Nodup)
    (w : ℝ) (hw : w ∉ L) (k : ℕ) (hk : k ≤ L.length) :
    adjacentDenom L / adjacentDenom (L.insertIdx k w) =
      insertionWeight L.length (fun i => 1/(w-L.getD (i-1) 0)) k := by
  have hnz := denom_ne_zero_of_nodup L hnd
  by_cases h0 : k = 0
  · subst k
    cases L with
    | nil => simp at hn
    | cons a R =>
      have hwa : w ≠ a := fun h => hw (by simp [h])
      simpa [insertionWeight,List.getD_eq_getElem?_getD] using
        insertion_denominator_ratio_first a w R hnz hwa
  · by_cases hLast : k = L.length
    · let i := L.length-1
      have hi : i < L.length := by dsimp [i]; omega
      have hii : i+1 = L.length := by dsimp [i]; omega
      have H : L = L.take i ++ [L[i]] := by
        simp [hii]
      have hW : w ≠ L[i] := fun he => hw (he ▸ List.getElem_mem hi)
      have hd : adjacentDenom (L.take i ++ [L[i]]) ≠ 0 := by
        rwa [← H]
      rw [insertionWeight,ite_eq_right h0,ite_eq_left hLast,hLast,
        List.insertIdx_length_self,getD_shifted L i hi]
      conv_lhs =>
        rw [show adjacentDenom L = adjacentDenom (L.take i ++ [L[i]]) from congrArg adjacentDenom H,
          show L++[w] = L.take i ++ [L[i],w] by
            exact (congrArg (fun x => x++[w]) H).trans (by rw [List.append_assoc]; rfl)]
      exact insertion_denominator_ratio_last (L.take i) L[i] w hd hW
    · let i := k-1
      have hik : i+1 = k := by dsimp [i]; omega
      have hki : k < L.length := by omega
      have hi : i < L.length := by omega
      let S := L.take i
      let R := L.drop (k+1)
      let a := L[i]
      let b := L[k]
      have HS : S.length = i := by simp [S, Nat.min_eq_left hi.le]
      have HL : L = S++a::b::R := by
        have h := List.take_append_drop i L
        rw [List.drop_eq_getElem_cons hi,hik,List.drop_eq_getElem_cons hki] at h
        exact h.symm
      have hp : (S++[a]).length = k := by simp [HS,hik]
      have HLi : L.insertIdx k w = S++a::w::b::R := by
        calc
          _ = ((S++[a]) ++ b::R).insertIdx ((S++[a]).length) w := by
            rw [hp]
            congr 1
            simpa using HL
          _ = _ := by rw [insertIdx_at_prefix]; simp
      have Hnd : (S++a::w::b::R).Nodup := by
        rw [← HLi]
        exact ((List.perm_insertIdx w L hk).nodup_iff).mpr (List.nodup_cons.mpr ⟨hw,hnd⟩)
      have ha : w ≠ a := fun he => hw (he ▸ List.getElem_mem hi)
      have hb : w ≠ b := fun he => hw (he ▸ List.getElem_mem hki)
      have Hi : k+1-1 = k := by omega
      rw [insertionWeight,ite_eq_right h0,ite_eq_right hLast,Hi,getD_shifted L i hi,getD_shifted L k hki]
      calc
        _ = adjacentDenom (S++a::b::R) / adjacentDenom (S++a::w::b::R) := by
          rw [← HLi,← HL]
        _ = _ := insertion_denominator_ratio_middle S R a b w ha hb (denom_ne_zero_of_nodup _ Hnd)

#print axioms actual_denominator_ratio
end KiwiLean.Speyer
