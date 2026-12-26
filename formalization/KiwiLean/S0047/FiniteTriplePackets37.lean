import KiwiLean.S0047.FiniteTripleSlots

/-! Three upper packets for the degree-37 source, with between three and five colours. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


namespace Degree37

theorem adjacent_three {D : ℕ} (fit : 6+1 ≤ D) :
    Packet D (6-1) (6+1) [6+1,6] [((2*6+1)+2)/3,((2*6+1)+1)/3,(2*6+1)/3] := by
  have S : columnShape [6+1,6] = (ShortColumns.shape 6 1).transpose :=
    (rev_append [6+1] [6]).trans (two_top_rects (by decide))
  have room : (ShortColumns.shape 6 1).transpose.colLen 0 ≤ D := by
    rw [colLen_transpose,Balance.short_rowLen];simp;omega
  refine ⟨S.symm ▸ room,?_⟩
  intro w V o bits counts
  rw [S]
  apply band_adjacent (by decide : 2 ≤ 6) _ _ room
  · have C : (∑j,V o j) = ((2*6+1)+2)/3 ∧ (∑j,V (o+1) j) = ((2*6+1)+1)/3 ∧
        (∑j,V (o+2) j) = (2*6+1)/3 ∧ True := counts
    rw [layout_size,block_mass]
    simp only [List.length_cons,List.length_nil,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,
      C.1,C.2.1,C.2.2.1]
  · exact (layout_height _ (block_bounded _ _ _ bits)).trans (by decide)


theorem three : Packet 64 5 10 [10,7,6] [10,7,6] := by
  exact (rectangle (D:=64) (h:=10) (b:=1) (by decide) (by decide)).stack
    ((rectangle (D:=64) (h:=7) (b:=1) (by decide) (by decide)).stack
     (rectangle (h:=6) (b:=1) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem four : Packet 64 5 10 [10,7,6] [10,5,4,4] :=
  (rectangle (D:=64) (h:=10) (b:=1) (by decide) (by decide)).stack
    (adjacent_three (by decide)) (by decide) (by decide) (by decide)

theorem five : Packet 64 5 10 [10,7,6] [10,4,3,3,3] :=
  (rectangle (D:=64) (h:=10) (b:=1) (by decide) (by decide)).stack
    (adjacent (h:=6) (by decide) (by decide)) (by decide) (by decide) (by decide)

#print axioms four
end Degree37

end
end KiwiLean.S0047.FiniteCore.TripleCap
