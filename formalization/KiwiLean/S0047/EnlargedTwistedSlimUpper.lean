import KiwiLean.S0047.EnlargedTwistedAdj
import KiwiLean.S0047.EnlargedTwistedGap
import KiwiLean.S0047.EnlargedTwistedRect
import KiwiLean.S0047.EnlargedTwistedBands
import KiwiLean.S0047.EnlargedColumnSource
import KiwiLean.S0047.EnlargedColumnLoads
/-! Width two requires a one-row type from the entire large pair, including
the gap-two case. At widths three through five, allocate the two individual
trivial column factors; their joint LR target has height at most two. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape Finset
open scoped BigOperators

lemma two_top_rects {e s:ℕ} (hs:0<s) :
    hAdd (rect e 1) (rect (e+s) 1)=(ShortColumns.shape e s).transpose:=by
  apply eq_of_rows;intro i
  rw [hAdd_row,rect_row,rect_row,YoungDiagram.rowLen_transpose,short_height_at]
  split_ifs <;>omega

theorem top_pair_one_row {e s D:ℕ} (ep:2≤e) (sp:s=1 ∨ s=2)
    (room:(ShortColumns.shape e s).transpose.colLen 0≤D):
    ∃u,Within D (e-1) u (ShortColumns.shape e s).transpose (rect 1 (2*e+s)):=by
  have pos:0<2*e+s:=by omega
  have sz:(rect 1 (2*e+s)).card=2*e+s:=by simp [rect_card]
  have h:(rect 1 (2*e+s)).colLen 0=1:=by simp [rect_col,pos]
  rcases sp with rfl|rfl
  · exact ⟨_,band_adjacent ep sz (by omega) room⟩
  · exact ⟨_,band_gap_two (by omega) sz (by omega) ⟨0,by rw [h]⟩ room⟩

theorem top_pair_two_rows {w e s D:ℕ} (ep:2≤e) (sp:0<s) (room:e+s≤D)
    (a b:Fin w→ℕ) (ab:∀j,a j≤1) (bb:∀j,b j≤1)
    (massA:(∑j,a j)=e) (massB:(∑j,b j)=e+s):
    (layout (fun j=>a j+b j)).colLen 0≤2 ∧ 
    Within D (e-1) (e+s) (ShortColumns.shape e s).transpose (layout (fun j=>a j+b j)):=by
  constructor
  · apply layout_height;intro j;have A:=ab j;have B:=bb j;omega
  · let L:=joint a b
    have rA:(rect e 1).colLen 0≤D:=by rw [rect_col];simp;omega
    have rB:(rect (e+s) 1).colLen 0≤D:=by simpa [rect_col] using room
    have X:Within D (e-1) e (rect e 1) (inn L):=by
      rw [show inn L=layout a from joint_left ..,layout_ones _ ab,massA]
      simpa only [Nat.mul_one] using band_rectangle (u:=e) (b:=1) (by omega) rA
    have Y:Within D ((e+s)-1) (e+s) (rect (e+s) 1) (wt L):=by
      rw [show wt L=layout b from joint_right ..,layout_ones _ bb,massB]
      simpa only [Nat.mul_one] using band_rectangle (u:=e+s) (b:=1) (by omega) rB
    have T:=band_join (by omega:e≤e+s-1) (by omega:e-1≤e+s-1) (by omega:e≤e+s)
        L (hAdd_bounded rA rB) X Y
    simpa only [L,joint_out,two_top_rects sp] using T

#print axioms top_pair_one_row
#print axioms top_pair_two_rows
end
end KiwiLean.S0047.ColumnLR
