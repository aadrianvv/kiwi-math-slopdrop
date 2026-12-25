import KiwiLean.S0047.EnlargedTwistedRect
import KiwiLean.S0047.EnlargedTwistedAdj
import KiwiLean.S0047.EnlargedTwistedGap
import KiwiLean.S0047.EnlargedTwistedBands
import KiwiLean.S0047.EnlargedTopLoads
import KiwiLean.S0047.EnlargedMiddlePaletteReal
import KiwiLean.S0047.EnlargedLowPalette

/-! The three upper physical columns of the enlarged staircase synchronize
on the same original target slots. The single marked column in odd parity
forces an odd load without losing the five-row upper bound. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape ShortTail Finset
open scoped BigOperators

theorem standalone_top {w D m r:ℕ} (hm:6≤m)
    (room:m+r/2+(r%2)≤D) (a:Fin w→ℕ)
    (aBits:∀i,a i≤1) (aMass:(∑i,a i)=m-2)
    (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) (z:Fin w) (empty:∀i,i<4→V (0+i) z=0)
    (C:Counts V 0 (Demand.marked m r)):
    let e:=m+r/2-1
    let x:=fun i=>a i+capLoad V 0 r z i
    (layout x).colLen 0≤5 ∧
      ∃u, Within D (m-3) u
        (hAdd (rect (m-2) 1) (ShortColumns.shape e (1+r%2)).transpose) (layout x):=by
  dsimp only
  let c:=capLoad V 0 r z
  let L:=joint a c
  let d:=2*m-1+r-r%2
  let e:=m+r/2-1
  have B:(∑j,V 0 j)=(d+3)/4 ∧ (∑j,V 1 j)=(d+2)/4 ∧
      (∑j,V 2 j)=(d+1)/4 ∧ (∑j,V 3 j)=d/4 ∧ True:=C
  obtain ⟨z0,z1,z2,z3,_⟩:=B
  have sz:(layout c).card=d+r%2:=cap_mass V z z0 z1 z2 z3
  have height:(layout c).colLen 0≤4:=cap_height V z bits empty
  have Xroom:(rect (m-2) 1).colLen 0≤D:=by
    rw [rect_col,ite_eq_left (by decide : 0<1)];omega
  have X:Within D (m-3) (m-2) (rect (m-2) 1) (inn L):=by
    rw [show inn L=layout a from joint_left ..,layout_ones _ aBits,aMass]
    simpa only [Nat.sub_sub,Nat.reduceAdd,Nat.mul_one] using
      band_rectangle (u:=m-2) (b:=1) (by omega) Xroom
  have eId:d=2*e+1:=by dsimp [e,d];omega
  have ePos:2≤e:=by dsimp [e];omega
  constructor
  · apply layout_height;intro i
    have A:=aBits i
    by_cases h:i=z
    · subst i;rw [cap_token _ _ empty];omega
    · have H:=block_bounded V 0 4 bits i
      simp only [capLoad,extra,ite_eq_right h,Nat.add_zero];omega
  · by_cases s:r%2=0
    · rw [s,Nat.add_zero]
      have Yroom:(ShortColumns.shape e 1).transpose.colLen 0≤D:=by
        rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;dsimp [e];omega
      have Y:Within D (e-1) (e+1) (ShortColumns.shape e 1).transpose (wt L):=by
        rw [show wt L=layout c from joint_right ..]
        exact band_adjacent ePos (by omega) height Yroom
      refine ⟨e+1,?_⟩
      have A:=band_join (by dsimp [e];omega : m-2≤e-1) (by dsimp [e];omega : m-3≤e-1)
        (by dsimp [e];omega : m-2≤e+1) L (hAdd_bounded Xroom Yroom) X Y
      simpa only [L,joint_out,c,e] using A
    · have p:r%2=1:=by omega
      rw [p]
      have Yroom:(ShortColumns.shape e 2).transpose.colLen 0≤D:=by
        rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;dsimp [e];omega
      have Y:Within D (e-1) (2*e+3) (ShortColumns.shape e 2).transpose (wt L):=by
        rw [show wt L=layout c from joint_right ..]
        exact band_gap_two (by omega) (by omega) height (cap_odd V z empty p) Yroom
      refine ⟨2*e+3,?_⟩
      have A:=band_join (by dsimp [e];omega : m-2≤e-1) (by dsimp [e];omega : m-3≤e-1)
        (by dsimp [e];omega : m-2≤2*e+3) L (hAdd_bounded Xroom Yroom) X Y
      simpa only [L,joint_out,c,e] using A

#print axioms standalone_top
end
end KiwiLean.S0047.ColumnLR
