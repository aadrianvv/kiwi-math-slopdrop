import KiwiLean.S0047.EnlargedTwistedSlimAllocation
import KiwiLean.S0047.EnlargedTwistedSlimBottom
import KiwiLean.S0047.EnlargedTwistedSlimJoin
import KiwiLean.S0047.EnlargedTwistedMiddle
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

theorem both_of_narrow_rows {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (rpos:0<r) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (h2:2≤x) (h5:x≤5) (rows:μ.rowLens=x::y::xs) (head:x=μ.rowLen 0):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  obtain ⟨rfit,V,bits,C,all⟩:=slim_true_allocation μ xs hm R area h2 h5 rows head
  let D:=m+r/2+r%2
  let e:=m+r/2-1
  let s:=1+r%2
  let ds:=Demand.middle 2 (m-4)
  have ep:2≤e:=by dsimp only [e];omega
  have high:e+s≤D:=by dsimp only [D,e,s];omega
  have fr:(ShortColumns.shape e s).transpose.colLen 0≤D:=by
    rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;omega
  have room:(enlarged m (r/2) s (by omega) (by dsimp [s];omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D,s];omega
  have mid (o:ℕ) (X:Counts V o ds): Within D 2 (m-2)
      (middleSource (columnShape []) 2 (m-4)) (layout (blockLoad V o ds.length)):=by
    have H:=standalone_middle (D:=D) (by decide:2≤2) V bits (m-4) o (by omega) (by dsimp only [D];omega) X
    simpa only [show 2+(m-4)=m-2 by omega,ds] using H
  have a3:slimA x+slimB x=3:=by dsimp [slimA,slimB];split_ifs <;>decide
  obtain ⟨botH,p,B⟩:=slim_bottom_type (D:=D) (by dsimp only [D];omega) rpos rfit a3
    (by dsimp [slimA];split_ifs <;>decide)
  let bot:=slimBottom (w:=xs.length) (slimA x) (slimB x) r
  let cap:=slimCap x y xs
  have literal:layout cap=μ.transpose:=slim_cap_eq μ xs rows
  by_cases narrow:x=2
  · have yes:(∑j,V 0 j)=2*m-1+r ∧ Counts V 1 ds:=by
      simpa only [slimPalette,slimHead,ite_eq_left narrow,List.cons_append,List.nil_append,Counts,ds] using C
    have tot:2*m-1+r=2*e+s:=by dsimp only [e,s];omega
    have flat:layout (V 0)=rect 1 (2*e+s):=by rw [layout_ones _ (bits 0),yes.1,tot]
    obtain ⟨u,T⟩:=top_pair_one_row (D:=D) ep (by dsimp [s];omega:s=1 ∨ s=2) fr
    rw [←flat] at T
    have small:(layout (V 0)).colLen 0<slimA x:=by
      rw [flat,rect_col,ite_eq_left (show 0<2*e+s by omega),show slimA x=2 from ite_eq_left narrow];decide
    have H:=slim_join (m:=m) (b:=r/2) (s:=s) (by omega) (by dsimp [s];omega) room
      (V 0) (blockLoad V 1 ds.length) bot T (mid 1 yes.2) p B small botH
    have eq:(fun j=>V 0 j+blockLoad V 1 ds.length j+bot j)=cap:=by
      funext j
      have E:=all j
      have len:(slimPalette x m r).length=1+ds.length:=by simp [slimPalette,slimHead,narrow,ds,Nat.add_comm]
      rw [len,block_append] at E
      simpa only [blockLoad,sum_range_one,Nat.zero_add,bot,cap] using E
    rw [eq,literal,YoungDiagram.transpose_transpose] at H
    exact H
  · have yes:(∑j,V 0 j)=e ∧ (∑j,V 1 j)=e+s ∧ Counts V 2 ds:=by
      have er:m+r/2+r%2=e+s:=by dsimp only [e,s];omega
      simpa only [slimPalette,slimHead,ite_eq_right narrow,List.cons_append,List.nil_append,Counts,e,ds,←er] using C
    obtain ⟨upper,T⟩:=top_pair_two_rows (D:=D) ep (by dsimp [s];omega) high (V 0) (V 1)
      (bits 0) (bits 1) yes.1 yes.2.1
    have small:(layout (fun j=>V 0 j+V 1 j)).colLen 0<slimA x:=by
      have A:slimA x=3:=ite_eq_right narrow
      omega
    have H:=slim_join (m:=m) (b:=r/2) (s:=s) (by omega) (by dsimp [s];omega) room
      (fun j=>V 0 j+V 1 j) (blockLoad V 2 ds.length) bot T (mid 2 yes.2.2) p B small botH
    have eq:(fun j=>(V 0 j+V 1 j)+blockLoad V 2 ds.length j+bot j)=cap:=by
      funext j
      have E:=all j
      have len:(slimPalette x m r).length=2+ds.length:=by simp [slimPalette,slimHead,narrow,ds,Nat.add_comm];omega
      rw [len,block_append] at E
      simpa only [blockLoad,sum_range_succ,sum_range_zero,sum_range_one,Nat.zero_add,Nat.add_zero,bot,cap] using E
    rw [eq,literal,YoungDiagram.transpose_transpose] at H
    exact H
#print axioms both_of_narrow_rows
end
end KiwiLean.S0047.ColumnLR
