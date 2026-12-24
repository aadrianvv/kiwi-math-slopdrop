import KiwiLean.S0047.EnlargedColumnLoads
import KiwiLean.S0047.EnlargedExtendAdjacent
import KiwiLean.S0047.EnlargedExtendRectangle
import KiwiLean.S0047.EnlargedGapPortCells
/-! Every short-column color in the middle HSTZ palette acts on the desired
original column. The true two-column projections and the one exact unpaired
projection are recombined by induction; there are no local multiplicity
assumptions on any middle packet. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape ShortTail Finset
open scoped BigOperators

def middleSource (α:YoungDiagram) (k:ℕ):ℕ→YoungDiagram
 | 0=>α
 | 1=>hAdd α (rect (k+1) 1)
 | l+2=>hAdd (middleSource α k l) (ShortColumns.shape (k+l+1) 1).transpose

def Counts {w:ℕ} (V:ℕ→Fin w→ℕ):ℕ→List ℕ→Prop
 | _,[]=>True
 | o,c::cs=>(∑j,V o j)=c ∧ Counts V (o+1) cs

theorem middle_room {α:YoungDiagram} {k D:ℕ} (h:α.colLen 0≤D) :
    ∀ l,k+l≤D→(middleSource α k l).colLen 0≤D
 | 0,_=>h
 | 1,R=>hAdd_bounded h (by rw [rect_col,ite_eq_left (by decide : 0<1)];omega)
 | l+2,R=>hAdd_bounded (middle_room h l (by omega)) (by rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;omega)

theorem signed_middle_palette {w D k:ℕ} {α:YoungDiagram} (hk:2≤k)
    (a:Fin w→ℕ) (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) (hα:α.colLen 0≤D)
    (start:∀p,Masked (bottomLetters k D) α (layout a) p):
    ∀ l o,k+l≤D→Counts V o (Demand.middle k l)→ ∀p,
      Masked (bottomLetters (k+l) D) (middleSource α k l)
        (layout (fun j=>a j+blockLoad V o (Demand.middle k l).length j)) p
 | 0,_,_,_,p=>by simpa only [Demand.middle,List.length_nil,blockLoad,Finset.range_zero,Finset.sum_empty,Nat.add_zero,middleSource] using start p
 | 1,o,R,C,p=>by
    let L:=joint a (V o)
    have size:(∑j,V o j)=k+1:=C.1
    have right:wt L=rect 1 ((k+1)*1):=by simp only [L,joint_right,layout_ones _ (bits o),size,Nat.mul_one]
    have room:(rect (k+1) 1).colLen 0≤D:=by rw [rect_col,ite_eq_left (by decide : 0<1)];omega
    have left:∀p,Masked (bottomLetters k D) α (inn L) p:=by simpa only [L,joint_left] using start
    have Z:=extend_by_rectangle (k:=k) (u:=k+1) (b:=1) (by omega) (by omega) L right room (hAdd_bounded hα room) left p
    simpa [L,joint_out,Demand.middle,blockLoad,middleSource] using Z
 | l+2,o,R,C,p=>by
    let n:=(Demand.middle k l).length
    let d:=2*(k+l)+3
    have Z:(∑j,V o j)=(d+3)/4 ∧ (∑j,V (o+1) j)=(d+2)/4 ∧
        (∑j,V (o+2) j)=(d+1)/4 ∧ (∑j,V (o+3) j)=d/4 ∧ Counts V (o+4) (Demand.middle k l):=C
    obtain ⟨z0,z1,z2,z3,tail⟩:=Z
    let old := fun j=>a j+blockLoad V (o+4) n j
    let new := blockLoad V o 4
    let L:=joint old new
    have left:∀p,Masked (bottomLetters (k+l) D) (middleSource α k l) (inn L) p:=by
      simpa only [L,joint_left,old,n] using signed_middle_palette hk a V bits hα start l (o+4) (by omega) tail
    have sz:(wt L).card=2*(k+l+1)+1:=by
      rw [show wt L=layout new from joint_right ..,layout_size]
      change (∑j,blockLoad V o 4 j)=_
      rw [block_mass]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Nat.zero_add,z0,z1,z2,z3]
      dsimp [d] at *;omega
    have height:(wt L).colLen 0≤4:=by rw [show wt L=layout new from joint_right ..];exact layout_height _ (block_bounded V o 4 bits)
    have room:(ShortColumns.shape (k+l+1) 1).transpose.colLen 0≤D:=by rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;omega
    have Z:=extend_by_adjacent (k:=k+l) (r:=k+l+1) (by omega) (by omega) L sz height room
      (hAdd_bounded (middle_room hα l (by omega)) room) left p
    have len:(Demand.middle k (l+2)).length=4+n:=by simp [Demand.middle,Demand.four,n];omega
    have E:(fun j=>a j+blockLoad V o (Demand.middle k (l+2)).length j)=(fun j=>old j+new j):=by
      funext j;rw [len,block_append];dsimp only [old,new];omega
    rw [E]
    simpa only [L,joint_out,middleSource,Nat.add_assoc] using Z
#print axioms signed_middle_palette
end
end KiwiLean.S0047.ColumnLR

