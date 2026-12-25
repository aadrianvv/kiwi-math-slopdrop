import KiwiLean.S0047.EnlargedTwistedEdgeAllocation
import KiwiLean.S0047.EnlargedTwistedEdgeTop
import KiwiLean.S0047.EnlargedTwistedSlimBottom
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedRealPaletteAssembly
/-! Close the even-index edge by placing the actual three Specht blocks in
separated output bands. Six upper rows cannot absorb the ten-cell bottom
column, so the cyclic vector splits in both swap eigenspaces. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

theorem both_of_even_edge {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (even:m%2=0) (rpos:0<r) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (wide:10≤x) (bound:x≤2*m) (rows:μ.rowLens=x::y::xs) (other:∀v∈y::xs,v≤2):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  obtain ⟨fit,V,bits,C,all⟩:=edge_true_allocation μ xs hm even R area wide bound rows other
  let D:=m+r/2+r%2
  let e:=m+r/2-1;let s:=1+r%2
  let g:=[e,m+r/2+r%2]
  let a:=Demand.middle (m-4) 2
  let b:=Demand.middle 4 (m-8)
  let t:=blockLoad V 0 6
  let mid:=blockLoad V 6 b.length
  let z:=slimBottom (w:=xs.length) 10 0 r
  let cap:=slimCap x y xs
  have P:=counts_append V 0 (g++a) b C
  have Q:=counts_append V 0 g a P.1
  have Ca:Counts V 2 a:=Q.2
  have Cb:Counts V 6 b:=P.2
  have ma:(∑j,V 0 j)=e:=Q.1.1
  have ma2:(∑j,V 1 j)=e+s:=by
    have H:(∑j,V 1 j)=m+r/2+r%2:=Q.1.2.1
    dsimp only [e,s];omega
  have T:=edge_real_top (D:=D) (m:=m) (b:=r/2) (s:=s) hm (by dsimp only [s];omega)
    (by dsimp only [D,s];omega) V bits ma ma2 Ca
  have M:=standalone_middle (D:=D) (by decide:2≤4) V bits (m-8) 6 (by omega) (by dsimp only [D];omega) Cb
  rw [show 4+(m-8)=m-4 by omega] at M
  obtain ⟨height,p,B⟩:=thin_column_bottom_type (k:=4) (a:=10) (b:=0) (D:=D)
    (by decide) (by dsimp only [D];omega) rpos fit (by rw [staircase_card]) (by decide)
  obtain ⟨u,T⟩:=T;obtain ⟨v,M⟩:=M
  have room:(enlarged m (r/2) s (by omega) (by dsimp only [s];omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D,s];omega
  obtain ⟨L,LR,number,stop⟩:=k_ordered_columns (k:=4) (m:=m) (b:=r/2) (s:=s) (by decide) (by omega) (by dsimp only [s];omega)
  have th:(layout t).colLen 0≤6:=layout_height t (block_bounded V 0 6 bits)
  have H:=twisted_layout (k:=4) (h:=10) (L:=4) (U:=m-4) L LR (enlarged_self_transpose ..)
    (hAdd_bounded T.2.choose M.2.choose) room stop number t mid z
    (by omega) height u v p _ _ _ (by omega) (fun _ I=>I.1) (fun _ I=>I.2) (fun _ I=>I.1)
    (fun _ I=>I) T M B
  have E:(fun j=>t j+mid j+z j)=cap:=by
    funext j
    have S:=all j
    have len:(edgePalette m r).length=6+b.length:=by change ((g++a)++b).length=6+b.length;rw [List.length_append];rfl
    rw [len,block_append] at S
    exact S
  rw [E,show layout cap=μ.transpose from slim_cap_eq μ xs rows,YoungDiagram.transpose_transpose] at H
  exact H
#print axioms both_of_even_edge
end
end KiwiLean.S0047.ColumnLR
