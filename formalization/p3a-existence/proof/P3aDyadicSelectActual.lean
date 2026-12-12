import P3aDyadicActualCover

namespace KiwiLean.P3a
open KiwiLean.FlagshipP3aOnset

theorem profileList_pairwise (N : ℕ) (g : ℕ → ℕ) :
    (profileList N g).Pairwise (·≤·) := Multiset.pairwise_sort _ _

theorem lt_nine_of_cost {L : List ℕ} (h : cost L≤296) {j : ℕ} (hj : j∈L) : j<9 := by
  by_contra! h9
  have H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h9
  have hc : 2^j≤cost L := List.single_le_sum (fun _ _ => Nat.zero_le _) (2^j) (List.mem_map_of_mem hj)
  norm_num at H
  omega

theorem dyadic_select_2 {L : List ℕ} (hL : L.length=2) (hs : L.Pairwise (·≤·))
    (hB : BooleanCover L) (hc : cost L≤66) : L=[1,6] := by
  have H := fun j (hj : j∈L) => lt_nine_of_cost (hc.trans (by decide)) hj
  cases L with
  | nil => simp at hL
  | cons a tail =>
    cases tail with
    | nil => simp at hL
    | cons b tail =>
      cases tail with
      | cons z rest => simp at hL
      | nil =>
        let a' : Fin 9 := ⟨a,H a (by simp)⟩
        let b' : Fin 9 := ⟨b,H b (by simp)⟩
        simp at hs
        exact finite_two_direct a' b' (show a≤b by tauto) hc (prefixBoolean_of_cover 12 hB)

theorem dyadic_select_3 {L : List ℕ} (hL : L.length=3) (hs : L.Pairwise (·≤·))
    (hB : BooleanCover L) (hc : cost L≤296) : L=[3,5,8] := by
  have H := fun j (hj : j∈L) => lt_nine_of_cost (hc.trans (by decide)) hj
  cases L with
  | nil => simp at hL
  | cons a tail =>
    cases tail with
    | nil => simp at hL
    | cons b tail =>
      cases tail with
      | nil => simp at hL
      | cons c tail =>
        cases tail with
        | cons z rest => simp at hL
        | nil =>
          let a' : Fin 9 := ⟨a,H a (by simp)⟩
          let b' : Fin 9 := ⟨b,H b (by simp)⟩
          let c' : Fin 9 := ⟨c,H c (by simp)⟩
          simp at hs
          exact finite_three_direct a' b' c' (show a≤b by tauto) (show b≤c by tauto) hc (prefixBoolean_of_cover 16 hB)

theorem dyadic_select_4 {L : List ℕ} (hL : L.length=4) (hs : L.Pairwise (·≤·))
    (hB : BooleanCover L) (hc : cost L≤166) : L=[1,2,5,7] := by
  have H := fun j (hj : j∈L) => lt_nine_of_cost (hc.trans (by decide)) hj
  cases L with
  | nil => simp at hL
  | cons a tail =>
    cases tail with
    | nil => simp at hL
    | cons b tail =>
      cases tail with
      | nil => simp at hL
      | cons c tail =>
        cases tail with
        | nil => simp at hL
        | cons d tail =>
          cases tail with
          | cons z rest => simp at hL
          | nil =>
            let a' : Fin 9 := ⟨a,H a (by simp)⟩
            let b' : Fin 9 := ⟨b,H b (by simp)⟩
            let c' : Fin 9 := ⟨c,H c (by simp)⟩
            let d' : Fin 9 := ⟨d,H d (by simp)⟩
            simp at hs
            exact finite_four_direct a' b' c' d' (show a≤b by tauto) (show b≤c by tauto) (show c≤d by tauto) hc (prefixBoolean_of_cover 20 hB)

end KiwiLean.P3a
