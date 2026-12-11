import KiwiLean.WestDiagonal.WestAssemblyAlgebra

namespace KiwiLean.Wave56_7

theorem westAssemble_at (n : Nat) (o : List Nat) (gs : List (List Nat)) (i : Nat)
    (hi : i<o.length) (hG : gs.length=o.length+1) :
    westAssemble (o.map (westMarkDecode n)) gs =
      westAssemble ((o.take i).map (westMarkDecode n)) (gs.take (i+1)) ++
      westMarkDecode n o[i] :: westAssemble ((o.drop (i+1)).map (westMarkDecode n)) (gs.drop (i+1)) := by
  have E : o = o.take i ++ o[i] :: o.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop i o]
    rw [List.drop_eq_getElem_cons hi]
  conv_lhs => rw [E,List.map_append,List.map_cons]
  have hL : gs.length = (((o.take i).map (westMarkDecode n)) ++
      westMarkDecode n o[i] :: ((o.drop (i+1)).map (westMarkDecode n))).length+1 := by
    simp [hG,List.length_take,List.length_drop,min_eq_left (Nat.le_of_lt hi)]
    omega
  rw [westAssemble_around _ _ _ _ hL]
  simp [List.length_take,min_eq_left (Nat.le_of_lt hi)]

theorem westActualTail_count (n : Nat) (hn : 8≤n) (o : List Nat) (gs : List (List Nat))
    (i b : Nat) (hi : i<8) (hb : b≤3) (ho : o.length=8) (hg : gs.length=9)
    (hOrd : ∀ l∈gs, ∀ a∈l, a∈westOrdinaryAlphabet n) :
    (westKeep (b+1) (westAssemble ((o.drop (i+1)).map (westMarkDecode n)) (gs.drop (i+1)))).length =
      (o.drop (i+1)).countP (b < ·) +
        ((List.range' (i+1) (8-i)).map fun j => (gs[j]?.getD []).length).sum := by
  have hL : (gs.drop (i+1)).length = ((o.drop (i+1)).map (westMarkDecode n)).length+1 := by
    simp only [List.length_drop,List.length_map,ho,hg]
    omega
  have hOrd' (l : List Nat) (hl : l∈gs.drop (i+1)) (a : Nat) (ha : a∈l) : b<a := by
    have H := (westOrdinaryAlphabet_mem.mp (hOrd l (List.mem_of_mem_drop hl) a ha)).1
    omega
  rw [westAssemble_keep_len _ _ _ hL hOrd',List.countP_map]
  have hB (a : Nat) : b<westMarkDecode n a ↔ b<a := by
    unfold westMarkDecode
    split <;> omega
  have Hc : ((o.drop (i+1)).countP ((fun a => decide (b<a)) ∘ westMarkDecode n)) =
      (o.drop (i+1)).countP (b < ·) := by
    apply List.countP_congr
    intro a ha
    simp [hB]
  rw [Hc,Nat.add_comm]
  congr 1
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [hg]
  · intro j h₁ h₂
    have H₁ : j < gs.length-(i+1) := by simpa using h₁
    have HJ : i+(j+1)<gs.length := by omega
    simp [List.getElem?_eq_getElem HJ,Nat.add_comm,Nat.add_left_comm]

#print axioms westAssemble_at
#print axioms westActualTail_count
end KiwiLean.Wave56_7
