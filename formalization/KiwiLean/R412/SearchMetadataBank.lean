import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchRawLP
import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchForestActualIndex
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchForestPegWords
/-! Physical BFS matrix preparation, finite ordinal enumeration, true ticket and point readback with their work bounds. -/

/-! Eager physical arrays for the source and all listed forest ordinals.
All BFSs and tree-edge reads are paid before the LP or the bit tape is seen. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {X:Type} [Fintype X] [DecidableEq X]
def bakeGraph (edge:EdgeQ X) (c width:ℕ) (xs:List X) :=
  let t:=BFSWork.allPairs (edgeVal edge) xs
  (t.1,(t.2*(c+1)+xs.length^2+3)*(width+2)+5)
def graphBakeBill (m c width:ℕ):=(4*(m+2)^6*(c+1)+m^2+3)*(width+2)+5
theorem bakeGraph_work (edge:EdgeQ X) (c width:ℕ) (xs:List X) (hl:xs.length=Fintype.card X) :
    (bakeGraph edge c width xs).2≤graphBakeBill (Fintype.card X) c width := by
  have E:=ForestRead.all_probes (edgeVal edge) xs hl
  dsimp only [bakeGraph,graphBakeBill];rw [hl];gcongr
def resultEdge (t:Result X) (x y:X) := ForestRead.testWork x y t
omit [Fintype X] in
theorem resultEdge_val (t:Result X): edgeVal (resultEdge t)=t.test := by
  funext x y;exact (ForestRead.testWork_exact x y t).1
omit [Fintype X] in
theorem resultEdge_cost (t:Result X) (x y:X): (resultEdge t x y).2≤8*t.steps :=
  (ForestRead.testWork_exact x y t).2
def bakeOneTree (forest:List (Result X)) (xs:List X) (probe width:ℕ) (j:ℕ) :=
  let q:=ordinalRead forest j;let tree:=q.1.getD .leaf
  let t:=bakeGraph (resultEdge tree) probe width xs
  (t.1,q.2*(width+2)+t.2+4)
theorem bakeOneTree_val (ts:List (Result X)) (xs:List X) (c width j:ℕ):
    (bakeOneTree ts xs c width j).1=(BFSWork.allPairs (member ts j).test xs).1 := by
  simp only [bakeOneTree,bakeGraph,ordinalRead_val,resultEdge_val,member]
theorem bakeOneTree_cost (ts:List (Result X)) (xs:List X) (c width j:ℕ) (hl:xs.length=Fintype.card X):
    (bakeOneTree ts xs c width j).2≤(3*j+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (ordinalRead_cost ts j))
    (bakeGraph_work _ _ _ xs hl)) _
def bakeTreeDeck (ts:List (Result X)) (xs:List X) (c width n:ℕ) :=
  let ord:=physicalRange n
  let a:=wholeList (fun j:Fin n=>bakeOneTree ts xs c width j.val) ord.1
  (a.1,ord.2*(width+2)+a.2+4)
theorem bakeTreeDeck_val (ts:List (Result X)) (xs:List X) (c width n:ℕ):
    (bakeTreeDeck ts xs c width n).1=(List.finRange n).map
      (fun j=>(j,(BFSWork.allPairs (member ts j.val).test xs).1)) := by
  simp only [bakeTreeDeck,wholeList_val,physicalRange_val,bakeOneTree_val]
theorem bakeTreeDeck_cost (ts:List (Result X)) (xs:List X) (c width n:ℕ) (hl:xs.length=Fintype.card X):
    (bakeTreeDeck ts xs c width n).2≤8*(n+1)^2*(width+2)+
      (1+n*((3*n+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4+4))+4 := by
  let f:=fun j:Fin n=>bakeOneTree ts xs c width j.val
  have C:∀j:Fin n,(f j).2≤(3*n+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4 := fun j=>
    (bakeOneTree_cost ts xs c width _ hl).trans (by gcongr;exact j.isLt.le)
  have pay:=wholeList_work f (physicalRange n).1 _ (fun j _=>C j)
  have L:(physicalRange n).1.length=n:=by rw [physicalRange_val,List.length_finRange]
  rw [L] at pay
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (physicalRange_cost n)) pay) 4
def treeBankRead {n:ℕ} (a:List (Fin n×ForestRead.Store X)) (width:ℕ) (j:Fin n) :=
  let t:=pegRead [] j a
  (t.1,t.2*(width+2)+2)
theorem treeBankRead_val (ts:List (Result X)) (xs:List X) (c width n:ℕ) (j:Fin n):
    (treeBankRead (bakeTreeDeck ts xs c width n).1 width j).1=(BFSWork.allPairs (member ts j.val).test xs).1 := by
  rw [treeBankRead,bakeTreeDeck_val]
  exact pegRead_on [] _ _ j (List.mem_finRange j)
omit [Fintype X] [DecidableEq X] in
theorem treeBankRead_cost {n:ℕ} (a:List (Fin n×ForestRead.Store X)) (width:ℕ) (j:Fin n):
    (treeBankRead a width j).2≤(3*a.length+1)*(width+2)+2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work ..)) _
#print axioms bakeTreeDeck_val
#print axioms bakeTreeDeck_cost
#print axioms treeBankRead_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter



/-! Binding of all physical matrices to the shipped source and arbitrary
forest ordinal, with a true cost cap for each adjacency probe. Assumptions
apply to the input graph, never to the quality of the candidate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter ForestMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X}
abbrev BankTree := TreeId (b:=b) (X:=X)
theorem baked_source (edge:EdgeQ (b.Points (X:=X))) (cst width:ℕ) (H:edgeVal edge=b.augmented g c) (o:X):
    (bakeGraph edge cst width (b.points xs)).1=
      (rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).source.1 := by rw [bakeGraph,H];rfl
theorem baked_ordinal (ts:List (Result (b.Points (X:=X)))) (o:X)
    (F:ts=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o) (cst width:ℕ) (i:BankTree (b:=b) (X:=X)) :
    (treeBankRead (bakeTreeDeck ts (b.points xs) cst width (count (b:=b) (X:=X)^2)).1 width i).1=
      ((rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o).trees[i.val]).1 := by
  rw [treeBankRead_val,F]
  simp only [rowBank,ForestRead.bake,Vector.getElem_ofFn]
theorem baked_bounds (o:X) (hv:∀u,u∈xs) (i:BankTree (b:=b) (X:=X)) :
    let a:=rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o
    let m:=count (b:=b) (X:=X)
    a.source.1.length=(b.points xs).length^2 ∧ a.trees[i.val].1.length=(b.points xs).length^2 ∧
    ∀ x y,ForestRead.read a.source.1 x y≤m ∧ ForestRead.read a.trees[i.val].1 x y≤m := by
  let f:=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o
  simp only [rowBank,ForestRead.bake,Vector.getElem_ofFn]
  rw [BFSStore_size _ _ (b.points_complete hv),BFSStore_size _ _ (b.points_complete hv),pow_two]
  exact ⟨rfl,rfl,fun x y=>⟨BFSCell_bound _ _ (b.points_complete hv) x y,BFSCell_bound _ _ (b.points_complete hv) x y⟩⟩
theorem all_tree_edge_fees (G:SimpleGraph X) (H:Represents g G) (hg:G.Connected)
    (hv:∀u,u∈xs) (hn:2≤Fintype.card X) (o:X) (ts:List (Result (b.Points (X:=X))))
    (F:ts=rowRecords (b:=b) (g:=g) (c:=c) (xs:=xs) o) (i:BankTree (b:=b) (X:=X)) (x y:b.Points (X:=X)):
    (resultEdge (member ts i.val) x y).2≤8*treeCap (count (b:=b) (X:=X)) := by
  subst ts
  let m:=count (b:=b) (X:=X)
  have hc:2≤m:=by change 2≤Fintype.card (X⊕b.Nodes);rw [Fintype.card_sum];omega
  have P:=forest_spec (.inl o) (every_augmented b _ G H c) (b.points_complete hv) (Hair.connected G c.1 hg) hc
  exact (resultEdge_cost _ x y).trans (Nat.mul_le_mul_left 8 (P.2.2 i.val i.isLt))
#print axioms baked_source
#print axioms baked_ordinal
#print axioms all_tree_edge_fees
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow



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
    ⟨V j a z,(distCell_work (tree j).1 k maxd (V j) a z).trans (by unfold bankQueryFee;gcongr;exact F j)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (A i.1) (P j))
    (labelTicket_work _ _ _ _ _ _ _ _ _ U W)) _) _
#print axioms metadataMember_true
#print axioms metadataPoint_true
#print axioms metadataPoint_work
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
