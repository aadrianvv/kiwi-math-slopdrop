import KiwiLean.S0047.EnlargedTwistedRect
import KiwiLean.S0047.EnlargedTwistedAdj
import KiwiLean.S0047.EnlargedMiddlePaletteReal
import KiwiLean.S0047.EnlargedTwistedBands

/-! The isolated middle block lives on its actual bounded interval, rather than
a lower prefix of the full alphabet. The original columns remain aligned
through all LR updates. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape ShortTail Finset
open scoped BigOperators

lemma empty_hAdd (α : YoungDiagram) : hAdd (columnShape []) α = α := by
  apply eq_of_rows
  intro i
  simp [hAdd_row,columnShape_rowLen]

theorem standalone_middle {w D k:ℕ} (hk:2≤k)
    (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) :
    ∀ l o,0<l→k+l≤D→Counts V o (Demand.middle k l)→
      Within D k (k+l) (middleSource (columnShape []) k l)
        (layout (blockLoad V o (Demand.middle k l).length))
 | 0,_,P,_,_=>by omega
 | 1,o,_,R,C=>by
    have size:(∑j,V o j)=k+1:=C.1
    have room:(rect (k+1) 1).colLen 0≤D:=by
      rw [rect_col,ite_eq_left (by decide : 0<1)];omega
    have X:=band_rectangle (u:=k+1) (b:=1) (by omega) room
    have E:blockLoad V o (Demand.middle k 1).length=V o:=by
      funext i;simp [Demand.middle,blockLoad]
    rw [E,layout_ones _ (bits o),size,middleSource,empty_hAdd]
    simpa only [Nat.add_sub_cancel,Nat.mul_one] using X
 | l+2,o,_,R,C=>by
    let n:=(Demand.middle k l).length
    let d:=2*(k+l)+3
    have Z:(∑j,V o j)=(d+3)/4 ∧ (∑j,V (o+1) j)=(d+2)/4 ∧
        (∑j,V (o+2) j)=(d+1)/4 ∧ (∑j,V (o+3) j)=d/4 ∧ Counts V (o+4) (Demand.middle k l):=C
    obtain ⟨z0,z1,z2,z3,tail⟩:=Z
    let old := blockLoad V (o+4) n
    let new := blockLoad V o 4
    have sz:(layout new).card=2*(k+l+1)+1:=by
      rw [layout_size]
      change (∑j,blockLoad V o 4 j)=_
      rw [block_mass]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Nat.zero_add,z0,z1,z2,z3]
      dsimp [d] at *;omega
    have height:(layout new).colLen 0≤4:=layout_height _ (block_bounded V o 4 bits)
    have room:(ShortColumns.shape (k+l+1) 1).transpose.colLen 0≤D:=by
      rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;omega
    have Y:Within D (k+l) (k+(l+2)) (ShortColumns.shape (k+l+1) 1).transpose (layout new):=by
      simpa only [show k+l+1-1=k+l by omega,show k+l+1+1=k+(l+2) by omega] using band_adjacent (r:=k+l+1) (by omega) sz height room
    have len:(Demand.middle k (l+2)).length=4+n:=by simp [Demand.middle,Demand.four,n];omega
    have E:(blockLoad V o (Demand.middle k (l+2)).length)=(fun j=>old j+new j):=by
      funext j;rw [len,block_append];dsimp only [old,new];omega
    rw [E,middleSource]
    by_cases h:l=0
    · subst l
      simpa [middleSource,empty_hAdd,old,n,Demand.middle,blockLoad] using Y
    · let L:=joint old new
      have X:Within D k (k+l) (middleSource (columnShape []) k l) (inn L):=by
        simpa only [L,joint_left,old,n] using standalone_middle hk V bits l (o+4) (by omega) (by omega) tail
      have Xroom:(middleSource (columnShape []) k l).colLen 0≤D:=X.choose_spec.2.choose
      have YY:Within D (k+l) (k+(l+2)) (ShortColumns.shape (k+l+1) 1).transpose (wt L):=by simpa only [L,joint_right] using Y
      have joined:=band_join (by omega : k+l≤k+l) (by omega : k≤k+l) (by omega : k+l≤k+(l+2))
        L (hAdd_bounded Xroom room) X YY
      simpa only [L,joint_out] using joined

#print axioms standalone_middle
end
end KiwiLean.S0047.ColumnLR
