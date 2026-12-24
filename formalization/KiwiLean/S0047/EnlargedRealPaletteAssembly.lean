import KiwiLean.S0047.EnlargedMiddlePaletteReal
import KiwiLean.S0047.EnlargedColumnSource
import KiwiLean.S0047.EnlargedTopLoads
import KiwiLean.S0047.EnlargedExtendGapTwo

/-! A true signed lifting theorem for the entire concrete palette, including
the odd top column. Its output is the literal manuscript enlarged source.
Only the prescribed color allocation and its physical bottom are inputs. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

lemma counts_append {w:ℕ} (V:ℕ→Fin w→ℕ) (o:ℕ) (a b:List ℕ)
    (C:Counts V o (a++b)):Counts V o a ∧ Counts V (o+a.length) b:=by
  induction a generalizing o with
  | nil=>exact ⟨trivial,C⟩
  | cons x a ih=>
    obtain ⟨A,B⟩:=ih (o+1) C.2
    exact ⟨⟨C.1,A⟩,by simpa only [List.length_cons,Nat.add_right_comm,Nat.add_assoc] using B⟩

lemma middle_eq_prefix (α:YoungDiagram) (k:ℕ):∀l,middleSource α k l=columnPrefix α k l
 | 0=>rfl
 | 1=>rfl
 | l+2=>by rw [middleSource,columnPrefix,middle_eq_prefix α k l]

lemma actual_of_masked {D:ℕ} {a b:YoungDiagram} {p:Bool} {H:Fin (D*D)→Prop} (M:Masked H a b p):Occurs a b p:=by
  obtain ⟨S,h,F⟩:=M
  exact ⟨S,fun n x t=>(F n x t).ambient⟩

private lemma cap_degree (m r:ℕ) (hm:4≤m):
    2*m-1+r-r%2+r%2=2*(m+r/2-1)+(1+r%2):=by omega

theorem entire_signed_palette {m k r D w:ℕ} (hm:4≤m) (hk:2≤k) (fit:k≤m-2)
    (size:2*m+2*r+10≤D) (a:Fin w→ℕ) (V:ℕ→Fin w→ℕ) (z:Fin w)
    (bits:∀c i,V c i≤1) (zero:∀c,V c z=0)
    (C:Counts V 0 (Demand.palette m k r))
    (start:∀p,Masked (bottomLetters k D) (hAdd (staircase k) (armShape (r/2) (1+r%2))) (layout a) p):
    Both (enlarged m (r/2) (1+r%2) hm (by omega))
      (layout fun j=>a j+blockLoad V 0 (Demand.palette m k r).length j+extra z r j):=by
  let l:=m-k-2
  let u:=(Demand.middle k l).length
  let d:=2*m-1+r-r%2
  let q:=m+r/2-1
  let α:=hAdd (staircase k) (armShape (r/2) (1+r%2))
  let M:=middleSource α k l
  let old:=fun j=>a j+blockLoad V 0 u j
  let L:=joint old (capLoad V u r z)
  have km:k+l=m-2:=by dsimp only [l];omega
  have P:=counts_append V 0 (Demand.middle k l) (Demand.four d) C
  have mid:=P.1
  have top:Counts V u (Demand.four d):=by simpa only [u,Nat.zero_add] using P.2
  have mass:(wt L).card=d+r%2:=by
    rw [show wt L=layout (capLoad V u r z) from joint_right ..]
    exact cap_mass V z top.1 top.2.1 top.2.2.1 top.2.2.2.1
  have total:(wt L).card=2*q+(1+r%2):=mass.trans (cap_degree m r hm)
  have empty:∀i,i<4→V (u+i) z=0:=fun i _=>zero (u+i)
  have ht:(wt L).colLen 0≤4:=by rw [show wt L=layout (capLoad V u r z) from joint_right ..];exact cap_height V z bits empty
  have odd (h:r%2=1):∃i,(wt L).colLen i%2=1:=by rw [show wt L=layout (capLoad V u r z) from joint_right ..];exact cap_odd V z empty h
  have aroom:α.colLen 0≤D:=(start true).2.choose
  have space:k+l≤D:=by omega
  have Mroom:M.colLen 0≤D:=middle_room aroom l space
  have left:∀p,Masked (bottomLetters (k+l) D) M (inn L) p:=by
    rw [show inn L=layout old from joint_left ..]
    exact signed_middle_palette hk a V bits aroom start l 0 space mid
  have sep:k+l<q:=by dsimp only [q];omega
  have ge:2≤q:=by omega
  have R (e:ℕ) (he:e≤2):(ShortColumns.shape q e).transpose.colLen 0≤D:=by
    rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;dsimp only [q];omega
  have prod:Both (hAdd M (ShortColumns.shape q (1+r%2)).transpose) (out L):=by
    rcases (show r%2=0 ∨ r%2=1 by omega) with e|e
    · rw [e];intro p
      exact actual_of_masked (extend_by_adjacent ge sep L (by simpa only [e,Nat.reduceAdd] using total) ht (R 1 (by decide)) (hAdd_bounded Mroom (R 1 (by decide))) left p)
    · rw [e];intro p
      exact actual_of_masked (extend_by_gap_two sep L (by simpa only [e,Nat.reduceAdd] using total) ht (odd e) (R 2 le_rfl) (hAdd_bounded Mroom (R 2 le_rfl)) left p)
  have src:hAdd M (ShortColumns.shape q (1+r%2)).transpose=enlarged m (r/2) (1+r%2) hm (by omega):=by
    dsimp only [M,α,q,l];rw [middle_eq_prefix];exact endcap_source _ _ _ _ hm (by omega) fit
  have len:(Demand.palette m k r).length=u+4:=by simp [Demand.palette,l,u,Demand.four]
  rw [src,show out L=layout (fun j=>old j+capLoad V u r z j) from joint_out ..] at prod
  rw [len]
  convert prod using 3
  rw [block_append];simp only [old,capLoad,Nat.zero_add];omega

#print axioms entire_signed_palette
end
end KiwiLean.S0047.ColumnLR
