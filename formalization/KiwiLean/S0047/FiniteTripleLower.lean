import KiwiLean.S0047.FiniteTripleShort

/-! A compressed lower band from a three-step staircase and a short factor. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


def Lower (u c : List ℕ) := ∃ p, Masked (bottomLetters 3 64) (columnShape u) (columnShape c) p

theorem lower_join {u s c b v : List ℕ} (source : u.Perm (s++[3,2,1]))
    (target : c.Perm (b++v)) (size : v.sum = 6)
    (bound : ∀ i ∈ s, i ≤ 3) (extra : Masked (bottomLetters 3 64) (columnShape s)
      (columnShape b) true) : Lower u c := by
  have fit : (staircase 3).colLen 0 ≤ 64 := by rw [staircase_colLen]; decide
  have t : (columnShape v).card = (staircase 3).card := by
    rw [columnShape_card,size,staircase_card]
  obtain ⟨p,h⟩ := bottom_cyclic_some (by decide : 1 ≤ 3) le_rfl fit (canonicalTableau _ t)
  unfold Lower
  rw [Marked.perm_shape source,Marked.perm_shape target,rev_append,rev_append,stair3]
  exact ⟨_,h.horizontal extra (hAdd_bounded fit ((bounded bound).trans (by decide)))⟩

theorem lower_height {a : ℕ} {c : List ℕ} : a ≤ (columnShape (a::c)).colLen 0 := by
  by_cases h : a = 0
  · omega
  have row : 0 < (columnShape (a::c)).rowLen (a-1) := by
    simp [columnShape_rowLen,show a-1 < a by omega]
  have C := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr row)
  omega

theorem lower_layout {a b r w : ℕ} (h : r ≤ w) :
    layout (slimBottom (w:=w) a b r) = columnShape (a::b::List.replicate r 1) := by
  rw [slim_bottom_split h]
  apply eq_of_rows
  intro i
  simp only [hAdd_row,rect_row,columnShape_rowLen,List.countP_cons,List.countP_replicate,
    List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

#print axioms lower_join

end
end KiwiLean.S0047.FiniteCore.TripleCap
