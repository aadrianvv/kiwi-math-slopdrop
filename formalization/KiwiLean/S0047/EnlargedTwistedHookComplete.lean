import KiwiLean.S0047.EnlargedTwistedHookAllocation
import KiwiLean.S0047.EnlargedTwistedHookTop
import KiwiLean.S0047.EnlargedTwistedHookBottom
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedRealPaletteAssembly
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

theorem both_of_high_thin_tail {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (even:m%2=0) (rpos:0<r) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (wide:2*m-1≤x) (bound:x≤3*m+5) (rows:μ.rowLens=x::y::xs) (other:∀v∈y::xs,v≤2):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  let k:=2*((m-2)/4);let h:=min x (triangle k);let t:=triangle k-h
  have K:10≤k ∧ k%2=0 ∧ 2*k+2≤m ∧ m≤2*k+4 ∧ 2*k≤triangle k ∧
      3*m+5≤triangle k+(2*m-2*k-2) ∧ 2*triangle k+3*m+5≤triangle m:=hook_cut_budget hm even
  obtain ⟨kh,ke,kl,_,_,_,_⟩:=K
  obtain ⟨hh,fit,V,bits,C,all⟩:=hook_actual_allocation μ xs hm even R area wide bound rows other
  change 2*k-1≤h at hh
  change t+r≤xs.length at fit
  let D:=m+r/2+r%2;let e:=m+r/2-1;let s:=1+r%2
  let g:=[e,m+r/2+r%2]
  let a:=Demand.middle (m-k) (k-2)
  let b:=Demand.middle k (m-2*k)
  let o:=2+a.length
  let top:=blockLoad V 0 o
  let mid:=blockLoad V o b.length
  let z:=slimBottom (w:=xs.length) h 0 (t+r)
  let cap:=slimCap x y xs
  have P:=counts_append V 0 (g++a) b C
  have Q:=counts_append V 0 g a P.1
  have Ca:Counts V 2 a:=Q.2
  have gl:(g++a).length=o:=by rw [List.length_append];rfl
  have Cb:Counts V o b:=by simpa only [Nat.zero_add,gl] using P.2
  have ma:(∑j,V 0 j)=e:=Q.1.1
  have ma2:(∑j,V 1 j)=e+s:=by
    have H:(∑j,V 1 j)=m+r/2+r%2:=Q.1.2.1
    dsimp only [e,s];omega
  have T:=hook_real_top (D:=D) (m:=m) (b:=r/2) (s:=s) (k:=k) (by omega) kl
    (by dsimp only [s];omega) (by dsimp only [D,s];omega) V bits ma ma2 Ca
  have M:=standalone_middle (D:=D) (k:=k) (by omega) V bits (m-2*k) o (by omega) (by dsimp only [D];omega) Cb
  rw [show k+(m-2*k)=m-k by omega] at M
  have boxes:h+t=(staircase k).card:=by
    have ab:h≤triangle k:=min_le_right ..;have card:triangle k=(staircase k).card:=by rw [staircase_card];rfl
    dsimp only [t];omega
  obtain ⟨height,p,B⟩:=hook_bottom_type (k:=k) (a:=h) (t:=t) (D:=D)
    (by omega) (by dsimp only [D];omega) rpos fit boxes (by omega)
  obtain ⟨u,T⟩:=T;obtain ⟨v,M⟩:=M
  have room:(enlarged m (r/2) s (by omega) (by dsimp only [s];omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D,s];omega
  obtain ⟨L,LR,number,stop⟩:=k_ordered_columns (k:=k) (m:=m) (b:=r/2) (s:=s) (by omega) (by omega) (by dsimp only [s];omega)
  have th:(layout top).colLen 0≤o:=layout_height top (block_bounded V 0 o bits)
  have size:o=2*k-2:=by
    have J:=Demand.middle_len (m-k) (k-2)
    change 2+(Demand.middle (m-k) (k-2)).length=2*k-2
    omega
  have H:=twisted_layout (k:=k) (h:=h) (L:=k) (U:=m-k) L LR (enlarged_self_transpose ..)
    (hAdd_bounded T.2.choose M.2.choose) room stop number top mid z
    (by omega) height u v p _ _ _ (by omega) (fun _ I=>I.1) (fun _ I=>I.2) (fun _ I=>I.1)
    (fun _ I=>I) T M B
  have E:(fun j=>top j+mid j+z j)=cap:=by
    funext j
    have S:=all j
    change blockLoad V 0 (hookPalette k m r).length j+z j=cap j at S
    have len:(hookPalette k m r).length=o+b.length:=by change ((g++a)++b).length=o+b.length;rw [List.length_append,gl]
    rw [len,block_append,Nat.zero_add] at S
    exact S
  rw [E,show layout cap=μ.transpose from slim_cap_eq μ xs rows,YoungDiagram.transpose_transpose] at H
  exact H
#print axioms both_of_high_thin_tail
end
end KiwiLean.S0047.ColumnLR
