import KiwiLean.R412.SearchMetadataTickets
import KiwiLean.R412.SearchRawLP
import KiwiLean.R412.SearchForestPegWords

/-! Literal key reads for a prepared row. These use only the already baked
source and one selected tree matrix. No geometric or shortest-path oracle
enters the observed membership or point bits. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter ForestMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
abbrev StoreHere := ForestRead.Store (b.Points (X:=X))
variable (src:StoreHere (b:=b) (X:=X)) (tree:TreeId (b:=b) (X:=X)→StoreHere (b:=b) (X:=X)×ℕ)
  (site:w.Pins→b.Points (X:=X)×ℕ)
def metadataMember (width:ℕ) (R:ℕ×ℕ) (i:w.Label) :=
  let s:=site i.1;let d:=distCell src width s.1 i.2.2
  let v:=unaryLE d.1 R.1
  (v.1,s.2+d.2+v.2+R.2+4)
def metadataPoint (width:ℕ) (R:ℕ×ℕ) (i:w.Label) (x:b.Points (X:=X)) :=
  let s:=site i.1;let q:=tree i.2.1
  let t:=labelTicket (distCell src width) (distCell q.1 width) (b.points xs) s.1 x i.2.2 R.1
  (t.1,s.2+q.2+t.2+R.2+4)
theorem metadataMember_true (o:X) (hx:∀z,z∈xs) (width:ℕ) (R:ℕ×ℕ)
    (S:src=(rowBank (b:=b) (c:=c) (g:=g) (xs:=xs) o).source.1)
    (A:∀j,(site j).1=w.rowMark j) (Q:R.1=rangeD (b:=b) (D:=D)) (i:w.Label) :
    (w.metadataMember src site width R i).1=true ↔ i∈(w.write b.standardWords o).labels := by
  change (unaryLE _ _).1=true ↔ i∈(w.labelList b.standardWords).filter _
  rw [(unaryLE_val ..).1,decide_eq_true_iff,List.mem_filter,
    and_iff_right (w.label_cover hx i),labelBit,decide_eq_true_iff,distCell_val,S,A,Q]
theorem metadataPoint_true (o:X) (hx:∀z,z∈xs) (width:ℕ) (R:ℕ×ℕ)
    (S:src=(rowBank (b:=b) (c:=c) (g:=g) (xs:=xs) o).source.1)
    (F:∀k,(tree k).1=((rowBank (b:=b) (c:=c) (g:=g) (xs:=xs) o).trees[k.val]).1)
    (A:∀j,(site j).1=w.rowMark j) (Q:R.1=rangeD (b:=b) (D:=D)) (i:w.Label) (x:b.Points (X:=X)) :
    (w.metadataPoint src tree site width R i x).1=true ↔ x∈(w.write b.standardWords o).points i := by
  change (labelTicket _ _ _ _ _ _ _).1=true ↔ x∈ForestRead.ticketSet _ _ _ _ _ _
  rw [labelTicket_spec,ForestRead.ticketSet,List.mem_toFinset,List.mem_filter,
    and_iff_right (b.points_complete hx x),S,F,A,Q]
  rfl
def bankQueryFee (length k m:ℕ) := length*(2*k+5)+m+3
theorem metadataMember_work (k ns maxd sitePay:ℕ) (R:ℕ×ℕ)
    (S:src.length≤ns) (B:∀x y,ForestRead.read src x y≤maxd)
    (A:∀j,(site j).2≤sitePay) (i:w.Label) :
    (w.metadataMember src site k R i).2≤
      sitePay+bankQueryFee ns k maxd+(2*maxd+1)+R.2+4 := by
  let a:=site i.1;let d:=distCell src k a.1 i.2.2
  have P:d.2≤bankQueryFee ns k maxd:=(distCell_work src k maxd B ..).trans (by unfold bankQueryFee;gcongr)
  have V:d.1≤maxd:=B ..;have E:=(unaryLE_val d.1 R.1).2;have H:=A i.1
  change a.2+d.2+(unaryLE d.1 R.1).2+R.2+4≤_; change a.2≤_ at H;omega
theorem metadataPoint_work (k ns maxd sitePay treePay:ℕ) (R:ℕ×ℕ)
    (S:src.length≤ns) (F:∀i,(tree i).1.length≤ns)
    (B:∀x y,ForestRead.read src x y≤maxd) (V:∀i x y,ForestRead.read (tree i).1 x y≤maxd)
    (A:∀j,(site j).2≤sitePay) (P:∀i,(tree i).2≤treePay) (i:w.Label) (x:b.Points (X:=X)) :
    (w.metadataPoint src tree site k R i x).2≤
      sitePay+treePay+(equalBill maxd (bankQueryFee ns k maxd)+
        ((b.points xs).length*(equalBill maxd (bankQueryFee ns k maxd)+bankQueryFee ns k maxd+
          (2*maxd+1)+4+2)+1)+3)+R.2+4 := by
  let j:=i.2.1
  have U (a z): (distCell src k a z).1≤maxd ∧ (distCell src k a z).2≤bankQueryFee ns k maxd :=
    ⟨B a z,(distCell_work src k maxd B a z).trans (by unfold bankQueryFee;gcongr)⟩
  have W (a z): (distCell (tree j).1 k a z).1≤maxd ∧ (distCell (tree j).1 k a z).2≤bankQueryFee ns k maxd :=
    ⟨V j a z,(distCell_work (tree j).1 k maxd (V j) a z).trans (by unfold bankQueryFee;gcongr <;>exact F j)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (A i.1) (P j))
    (labelTicket_work _ _ _ _ _ _ _ _ _ U W)) _) _
#print axioms metadataMember_true
#print axioms metadataPoint_true
#print axioms metadataPoint_work
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
