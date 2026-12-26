import KiwiLean.S0047.FiniteTripleCap29

/-! Three colours for a pair of neighbouring columns leave space for a five-cell reserve. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem adjacent_three {D : ℕ} (fit : 5+1 ≤ D) :
    Packet D (5-1) (5+1) [5+1,5] [((2*5+1)+2)/3,((2*5+1)+1)/3,(2*5+1)/3] := by
  have S : columnShape [5+1,5] = (ShortColumns.shape 5 1).transpose :=
    (rev_append [5+1] [5]).trans (two_top_rects (by decide))
  have room : (ShortColumns.shape 5 1).transpose.colLen 0 ≤ D := by
    rw [colLen_transpose,Balance.short_rowLen];simp;omega
  refine ⟨S.symm ▸ room,?_⟩
  intro w V o bits counts
  rw [S]
  apply band_adjacent (by decide : 2 ≤ 5) _ _ room
  · have C : (∑j,V o j) = ((2*5+1)+2)/3 ∧ (∑j,V (o+1) j) = ((2*5+1)+1)/3 ∧
        (∑j,V (o+2) j) = (2*5+1)/3 ∧ True := counts
    rw [layout_size,block_mass]
    simp only [List.length_cons,List.length_nil,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,
      C.1,C.2.1,C.2.2.1]
  · exact (layout_height _ (block_bounded _ _ _ bits)).trans (by decide)

namespace Degree29

theorem upper5 : Packet 64 4 8 [8,6,5] [8,4,4,3] :=
  (rectangle (D:=64) (h:=8) (b:=1) (by decide) (by decide)).stack
    (adjacent_three (D:=64) (by decide)) (by decide) (by decide) (by decide)

theorem lower5 : Lower [3,3,2,1,1] [5,1,1,1,1,1] := by
  apply lower_join (s:=[3,1]) (b:=[1,1,1,1]) (v:=[5,1]) (by decide) (by decide)
    (by decide) (by decide)
  apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [columnShape_rowLen]
  decide

theorem cap5 : Cap 19 [8,4,4,3] 5 1 4 :=
  ⟨by decide,by decide,[8,6,5],[3,3,2,1,1],4,8,by decide,rfl,rfl,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,upper5,lower5⟩

#print axioms cap5
end Degree29

end
end KiwiLean.S0047.FiniteCore.TripleCap
