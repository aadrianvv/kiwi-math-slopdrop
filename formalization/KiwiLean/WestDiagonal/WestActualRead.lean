import KiwiLean.WestDiagonal.WestAssemblyAlgebra
import KiwiLean.WestDiagonal.WestActualTopEncoded

namespace KiwiLean.Wave56_7

def westMarkEncode (n x : Nat) : Nat :=
  if x≤3 then x else if n-4≤x then x-(n-4)+4 else 0

theorem westMarkEncodeOrdinary {n x : Nat} (hn : 8≤n)
    (hx : x∈westOrdinaryAlphabet n) : westMarkEncode n x = 0 := by
  obtain ⟨hl,hh⟩ := westOrdinaryAlphabet_mem.mp hx
  unfold westMarkEncode
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem westMarkEncodeDecode {n i : Nat} (hn : 8≤n) :
    westMarkEncode n (westMarkDecode n i) = i := by
  unfold westMarkDecode westMarkEncode
  by_cases H : i≤3
  · simp [H]
  · rw [ite_eq_right H,ite_eq_right (by omega),ite_eq_left (by omega)]
    omega

theorem westAssemble_snoc (u : List Nat) (m : Nat) (bs : List (List Nat)) (B : List Nat)
    (hL : bs.length = u.length+1) :
    westAssemble (u++[m]) (bs++[B]) = westAssemble u bs ++ m::B := by
  have H := westAssemble_around u [] m (bs++[B]) (by simp [hL])
  simp only [← hL] at H
  simpa [westAssemble] using H

theorem westAssemble_prefix_succ (n : Nat) (o : List Nat) (gs : List (List Nat))
    (i : Nat) (ho : i < o.length) (hg : i+1 < gs.length) :
    westAssemble ((o.take (i+1)).map (westMarkDecode n)) (gs.take (i+2)) =
      westAssemble ((o.take i).map (westMarkDecode n)) (gs.take (i+1)) ++
        westMarkDecode n o[i] :: gs[i+1] := by
  rw [List.take_succ_eq_append_getElem ho,show i+2=(i+1)+1 by omega,
    List.take_succ_eq_append_getElem hg,List.map_append,List.map_singleton,westAssemble_snoc]
  simp [List.length_take,min_eq_left (Nat.le_of_lt ho),min_eq_left (Nat.le_of_lt hg)]

private theorem westKeepOrdinary {n b : Nat} (hb : b≤3) (gs : List Nat)
    (h : ∀ a∈gs, a∈westOrdinaryAlphabet n) :
    westKeep (b+1) gs = gs := by
  unfold westKeep
  apply List.filter_eq_self.mpr
  intro a ha
  have := (westOrdinaryAlphabet_mem.mp (h a ha)).1
  exact decide_eq_true (by omega)

private theorem westMapOrdinary {n : Nat} (hn : 8≤n) (g : List Nat)
    (h : ∀ a∈g, a∈westOrdinaryAlphabet n) :
    g.map (westMarkEncode n) = List.replicate g.length 0 := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [List.map_cons,westMarkEncodeOrdinary hn (h _ (by simp)),ih (fun a ha => h a (by simp [ha]))]
    rfl

theorem profileBackwardWord_actual (n : Nat) (hn : 8≤n)
    (o : List Nat) (gs : List (List Nat)) (b i : Nat) (hb : b≤3)
    (hi : i ≤ o.length) (hG : i < gs.length)
    (hOrd : ∀ g∈gs, ∀ a∈g, a∈westOrdinaryAlphabet n) :
    profileBackwardWord o (fun j => (gs[j]?.getD []).length) b (List.range (i+1)).reverse =
      ((westKeep (b+1) (westAssemble ((o.take i).map (westMarkDecode n))
        (gs.take (i+1)))).map (westMarkEncode n)).reverse := by
  induction i with
  | zero =>
    cases gs with
    | nil => simp at hG
    | cons l g =>
      have h := hOrd l (by simp)
      rw [show (List.range (0+1)).reverse = [0] by decide]
      simp only [profileBackwardWord, List.getElem?_cons_zero,Option.getD_some,ite_true,
        List.append_nil]
      have E : westAssemble ((o.take 0).map (westMarkDecode n)) ((l::g).take (0+1))=l := by
        simp [westAssemble]
      rw [E,westKeepOrdinary hb l h,westMapOrdinary hn l h,List.reverse_replicate]
  | succ i ih =>
    have hOi : i<o.length := by omega
    have hg : i+1<gs.length := hG
    have hgi : i<gs.length := by omega
    have hB : ∀ a∈gs[i+1], a∈westOrdinaryAlphabet n := hOrd _ (List.getElem_mem hg)
    rw [westAssemble_prefix_succ n o gs i hOi hg,westKeep_append,
      List.range_succ,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,profileBackwardWord,
      List.getElem?_eq_getElem hg,Option.getD_some,Nat.succ_sub_one,
      List.getElem?_eq_getElem hOi,List.map_append,List.reverse_append,Nat.succ_ne_zero,ite_false]
    have H (a : Nat) : b+1≤westMarkDecode n a ↔ b<a := by
      unfold westMarkDecode
      split <;> omega
    by_cases h : o[i]≤b
    · have h' : westMarkDecode n o[i] < b+1 := by have := H o[i]; omega
      rw [ite_eq_left h,westKeep_cons_of_lt h',westKeepOrdinary hb _ hB,
        westMapOrdinary hn _ hB,List.reverse_replicate,ih (by omega) hgi]
    · have h' : b+1≤westMarkDecode n o[i] := (H _).mpr (by omega)
      rw [ite_eq_right h,westKeep_cons_of_le h',westKeepOrdinary hb _ hB]
      simp only [List.map_cons,westMarkEncodeDecode hn,List.reverse_cons]
      rw [westMapOrdinary hn _ hB,List.reverse_replicate,ih (by omega) hgi]
      simp [List.append_assoc]

#print axioms profileBackwardWord_actual
end KiwiLean.Wave56_7
