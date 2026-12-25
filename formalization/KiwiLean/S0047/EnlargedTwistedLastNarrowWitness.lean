import KiwiLean.S0047.EnlargedTwistedLastNarrowPackets
import KiwiLean.S0047.EnlargedTwistedColumns
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedTwistedRestore
import KiwiLean.S0047.EnlargedTwistedMiddle
import KiwiLean.S0047.BalancedArmCertifiedSeeds
import KiwiLean.S0047.EnlargedLiteralShortSpecht

/-! Literal finite allocation witnesses for the four remaining width-five
targets, with no numerical Kronecker coefficient treated as a proof. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket Contraction Finset
open scoped BigOperators

lemma bottom_five_with_short (ys:List ℕ)(cap:∀i∈ys,i≤4):
    columnShape (5::1::ys)=hAdd (columnShape [5,1]) (tailDiagram ys):=by
  rw [←pile_short ys cap]
  apply eq_of_rows;intro i
  simp only [columnShape_rowLen,hAdd_row,List.countP_cons,List.countP_nil,decide_eq_true_eq]
  omega

lemma finite_col_counts {w:ℕ}(V:ℕ→Fin w→ℕ)(o:ℕ)(ds:List ℕ)
    (H:∀i:Fin ds.length,(∑j,V (o+i.val) j)=ds.get i):Counts V o ds:=by
  induction ds generalizing o with
  | nil=>trivial
  | cons x xs ih=>
    constructor
    · simpa only [Fin.val_zero,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero] using H (0:Fin (x::xs).length)
    · apply ih
      intro i;have X:=H i.succ
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using X

theorem both_of_last_width_witness {r:ℕ}(rr:r=15∨r=17)(μ:YoungDiagram)
    (rows short:List ℕ)(rowsEq:μ.rowLens=rows)(wpos:1<rows.length)
    (shortlen:short.length+2=rows.length)(shmass:short.sum=r)(shcap:∀i∈short,i≤4)
    (V:ℕ→Fin rows.length→ℕ)(bits:∀c i,V c i≤1)
    (aMass:(∑j,V 4 j)=8)
    (empty:∀i,i<4→V (0+i) ⟨1,wpos⟩=0)(zero4:∀i,V 3 i=0)
    (mass:(∑j,capLoad V 0 r ⟨1,wpos⟩ j)=19+r)
    (midCounts:Counts V 5 (Demand.middle 3 4))
    (fill:∀j:Fin rows.length,
      (V 4 j+capLoad V 0 r ⟨1,wpos⟩ j)+blockLoad V 5 (Demand.middle 3 4).length j+
        (5::1::short).getD j.val 0=rows.getD j.val 0):
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ:=by
  let D:=10+r/2+r%2
  let z:Fin rows.length:=⟨1,wpos⟩
  let a:=V 4
  let x:=fun i=>a i+capLoad V 0 r z i
  let y:=blockLoad V 5 (Demand.middle 3 4).length
  let b:=fun i:Fin rows.length=>(5::1::short).getD i.val 0
  have p:r%2=1:=by omega
  obtain ⟨hx,u,pt,top⟩:=standalone_top_three rr (D:=D) (by omega) a (bits 4) aMass V bits z empty zero4 mass
  obtain ⟨s,mid⟩:=standalone_middle (D:=D) (by decide:2≤3) V bits 4 5 (by omega) (by dsimp only [D];omega) midCounts
  obtain ⟨_,arm⟩:=arm_of_load checkedShortArmSeeds short shmass shcap (Or.inl p)
  obtain ⟨hb,t,bot⟩:=standalone_bottom_five (D:=D) (by dsimp only [D];omega) arm
  have bEq:layout b=hAdd (columnShape [5,1]) (tailDiagram short):=by
    unfold layout
    change columnShape (List.ofFn (fun j:Fin rows.length=>(5::1::short).getD j.val 0))=_
    rw [ofFn_getD_length (by simp;omega),bottom_five_with_short short shcap]
  rw [←bEq] at hb bot
  obtain ⟨left,right,number,shortCols⟩:=three_ordered_columns (m:=10) (b:=r/2) (s:=1+r%2) (by decide) (by omega)
  have sizeA:(enlarged 10 (r/2) (1+r%2) (by decide) (by omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D];omega
  have B:=twisted_layout (k:=3) (h:=5) (L:=3) (U:=7) left right
    (enlarged_self_transpose ..) (hAdd_bounded top.2.choose mid.2.choose) sizeA shortCols number x y b
    (Nat.lt_succ_of_le hx) hb pt s t _ _ _ (by decide) (fun _ I=>I.1) (fun _ I=>I.2) (fun _ I=>I.1)
    (fun _ I=>I) top mid bot
  have eq:(fun j=>x j+y j+b j)=(fun j:Fin rows.length=>rows.getD j.val 0):=by
    funext j;exact fill j
  have literal:layout (fun j:Fin rows.length=>rows.getD j.val 0)=μ.transpose:=by
    unfold layout
    rw [ofFn_getD_length rfl,←original_columns μ.transpose,YoungDiagram.transpose_transpose,rowsEq]
  rw [eq,literal,YoungDiagram.transpose_transpose] at B
  exact B

#print axioms both_of_last_width_witness
end
end KiwiLean.S0047.ColumnLR
