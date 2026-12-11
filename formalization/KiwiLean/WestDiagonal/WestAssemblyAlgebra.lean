import KiwiLean.WestDiagonal.WestActualBlocks
import KiwiLean.WestDiagonal.WestActualTopKeys
import KiwiLean.WestDiagonal.WestProfileRead

namespace KiwiLean.Wave56_7

theorem westAssemble_around (u v : List Nat) (m : Nat) (bs : List (List Nat))
    (hL : bs.length = (u++m::v).length+1) :
    westAssemble (u++m::v) bs =
      westAssemble u (bs.take (u.length+1)) ++ m :: westAssemble v (bs.drop (u.length+1)) := by
  induction u generalizing bs with
  | nil =>
    cases bs with
    | nil => simp at hL
    | cons l bs => simp [westAssemble]
  | cons a u ih =>
    cases bs with
    | nil => simp at hL
    | cons l bs =>
      have hB : bs.length = (u++m::v).length+1 := by
        simp only [List.length_cons,List.cons_append] at hL ⊢
        omega
      simp only [List.cons_append,List.length_cons,westAssemble]
      rw [ih bs hB]
      simp [List.take_succ_cons,List.drop_succ_cons,westAssemble,List.append_assoc]

theorem westAssemble_keep_len (bs : List (List Nat)) (ms : List Nat) (b : Nat)
    (hL : bs.length=ms.length+1)
    (ha : ∀ l ∈ bs, ∀ a ∈ l, b<a) :
    (westKeep (b+1) (westAssemble ms bs)).length =
      (bs.map List.length).sum + ms.countP (b < ·) := by
  induction ms generalizing bs with
  | nil =>
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hL
    have H : westKeep (b+1) l = l := by
      unfold westKeep
      exact List.filter_eq_self.mpr fun a hx =>
        decide_eq_true (by have := ha l (by simp) a hx; omega)
    simp [westAssemble,H]
  | cons m ms ih =>
    cases bs with
    | nil => simp at hL
    | cons l bs =>
      have E : bs.length=ms.length+1 := by simpa using hL
      have ha' (L : List Nat) (hL : L∈bs) (a : Nat) (hA : a∈L) : b<a :=
        ha _ (List.mem_cons_of_mem _ hL) _ hA
      have H : westKeep (b+1) l = l := by
        unfold westKeep
        exact List.filter_eq_self.mpr fun a hx =>
          decide_eq_true (by have := ha l (by simp) a hx; omega)
      have I := ih bs E ha'
      simp only [westAssemble,westKeep_append,H,List.length_append,List.map_cons,List.sum_cons,List.countP_cons]
      by_cases J : b < m
      · have J' : b+1≤m := by omega
        rw [westKeep_cons_of_le J',List.length_cons,I]
        simp [J]
        omega
      · have J' : m < b+1 := by omega
        rw [westKeep_cons_of_lt J',I]
        simp [J]
        omega

#print axioms westAssemble_around
#print axioms westAssemble_keep_len
end KiwiLean.Wave56_7
