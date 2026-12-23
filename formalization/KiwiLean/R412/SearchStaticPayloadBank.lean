import KiwiLean.R412.SearchForestFullTape
import KiwiLean.R412.SearchStaticTags
import KiwiLean.R412.SearchMetadataBank
import KiwiLean.R412.SearchStaticGroundSchemas
import KiwiLean.R412.SearchStaticGrowthCircuit

/-! ## SearchStaticUnpackTrees -/
section
/-! Read back the serialized trees into one shape-typed table. Shape
equality is fixed host advice, unlike equality or search among source
vertices. Each vertex label in every recursive node is copied at the
chosen bit-width allowance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {h n:ℕ} {X:Type}
def readTreePayload (b:Shape h) (host width:ℕ) (u:SerialHit h X) : Result (b.Points (X:=X))×ℕ := by
  classical
  exact match u.2 with
    | none=>(.leaf,host+2)
    | some ⟨a,p⟩=>if T:a=b then
          let r:=copyTree (T ▸ p.2 : Result (b.Points (X:=X)))
          (r.1,host+r.2*(width+2)+5)
        else (.leaf,host+3)
theorem readTreePayload_hit (b:Shape h) (host width:ℕ) (i:ℕ) (pegs:List (b.Nodes×X)) (t:Result (b.Points (X:=X))) :
    let q:=readTreePayload b host width (i,some ⟨b,pegs,t⟩)
    q.1=t ∧ q.2≤host+8*t.steps*(width+2)+5 := by
  classical
  change (readTreePayload b host width (i,some ⟨b,pegs,t⟩)).1=t ∧ _
  simp only [readTreePayload]
  exact ⟨(copyTree_ok t).1,Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (copyTree_ok t).2) host) 5⟩
def unpackTrees (b:Shape h) (host width:ℕ) (hits:List (SerialHit h X)) :=
  let v:=wholeList (readTreePayload b host width) hits;let a:=mapRecords Prod.snd v.1
  (a.1,v.2+a.2+4)
private theorem rebuildArray {A:Type} (l:List A) (d:A) (m:ℕ) (H:l.length=m) :
    (List.finRange m).map (fun i=>l[i.val]?.getD d)=l := by
  subst m
  rw [←List.ofFn_eq_map]
  calc _ = List.ofFn l.get := by apply congrArg List.ofFn;funext i;simp only [List.getElem?_eq_getElem i.isLt,Option.getD_some];rfl
       _ = l := List.ofFn_get l
theorem unpack_original (b:Shape h) [Fintype X] [DecidableEq X] (g:Adj X) (G:SimpleGraph X)
    (xs:List X) (o:X) (c:b.Clues X) (pegs:List (b.Nodes×X)) (host width:ℕ)
    (R:Represents g G) (hg:G.Connected) (hx:∀x,x∈xs) (hn:2≤Fintype.card X) :
    let m:=Fintype.card (b.Points (X:=X));let T:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=g) (xs:=xs) o
    let l:List (SerialHit h X):=(List.finRange (m^2)).map (fun i=>(i.val,some ⟨b,pegs,member T i.val⟩))
    let q:=unpackTrees b host width l
    q.1=T ∧ q.2≤1+m^2*(host+8*treeCap m*(width+2)+5+4)+(4*m^2+1)+4 := by
  intro m T l q
  have two:2≤m:=by change 2≤Fintype.card (X⊕b.Nodes);rw [Fintype.card_sum];omega
  have F:=forest_spec (.inl o) (every_augmented b _ G R c) (b.points_complete hx) (Hair.connected G c.1 hg) two
  have size:T.length=m^2:=F.1
  have C (i:Fin (m^2)):=readTreePayload_hit b host width i.val pegs (member T i.val)
  have pay:∀x∈l,(readTreePayload b host width x).2≤host+8*treeCap m*(width+2)+5:=by
    intro x hmem;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hmem
    exact (C j).2.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (F.2.2 j.val j.isLt))) host) 5)
  have A:=wholeList_work (readTreePayload b host width) l _ pay
  have card:l.length=m^2:=by simp [l]
  rw [card] at A
  constructor
  · simp only [q,unpackTrees,mapRecords_val,wholeList_val,l,List.map_map,Function.comp_def,(C _).1]
    exact rebuildArray T .leaf _ size
  · simp only [q,unpackTrees,mapRecords_cost,wholeList_val,List.length_map,card]
    exact Nat.add_le_add_right (Nat.add_le_add_right A _) 4
#print axioms unpack_original
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
end


/-! ## SearchStaticSourcedBank -/
section
/-! Compute both a source matrix and a typed bank of the actual emitted
forest matrices from the serialized tree records. Every cardinality in the
runtime loop comes from the concrete augmented vertex list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Stretch.Cone.Run Stretch ForestMeter
variable {h n:ℕ}
structure BankDesk (b:Shape h) (X:Type) [Fintype X] where
  source : ForestRead.Store (b.Points (X:=X))
  trees : Shape.PreparedRow.TreeId (b:=b) (X:=X)→ForestRead.Store (b.Points (X:=X))×ℕ
  fee : ℕ
private theorem native_size (b:Shape h) :
    (b.points (List.finRange n)).length=Fintype.card (b.Points (X:=Fin n)) :=
  listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
def fromTreePayload (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n)))
    (host width:ℕ) : BankDesk z.2.key (Fin n):=by
  let b:=z.2.key;let p:=groundPoints b width (n,n+1) rfl
  have P:p.1=b.points (List.finRange n):=groundPoints_val ..
  let m:=p.1.length;let cap:=unaryMul m m
  have S:cap.1=Shape.PreparedRow.count (b:=b) (X:=Fin n)^2:=by
    simp only [cap,(unaryMul_val ..).1,m,P,native_size,pow_two]
  let ew:=edgeToll m;let tw:=8*treeCap m
  let g:=hairProbe rows z.2.pegs o
  let ts:=unpackTrees b host width hits
  let u:=bakeGraph g ew width p.1
  let v:=bakeTreeDeck ts.1 p.1 tw width cap.1
  exact ⟨u.1,fun j=>treeBankRead v.1 width (Fin.cast S.symm j),
    ts.2+p.2+p.1.length+cap.2+u.2+v.2+12⟩
theorem fromTreePayload_exact (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n)))
    (host width:ℕ) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    let b:=z.2.key;let u:=fromTreePayload rows o z hits host width
    let B:=Shape.PreparedRow.rowBank (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=List.finRange n) (c:=clues o z.2) o
    u.source=B.source.1 ∧ ∀j,(u.trees j).1=(B.trees[j.val]).1 := by
  intro b u B
  let p:=groundPoints b width (n,n+1) rfl
  have P:p.1=b.points (List.finRange n):=groundPoints_val ..
  have H:=unpack_original b (edgeVal (rowEdge rows)) G (List.finRange n) o (clues o z.2) z.2.pegs host width g hg
    List.mem_finRange (by simpa only [Fintype.card_fin] using hn)
  have T:(unpackTrees b host width hits).1=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows))
      (xs:=List.finRange n) (c:=clues o z.2) o:=by rw [F];exact H.1
  let edge:=hairProbe rows z.2.pegs o
  have E:edgeVal edge=b.augmented (edgeVal (rowEdge rows)) (clues o z.2):=
    hairProbe_actual b (clues o z.2) o rows z.2.pegs (fun _=>rfl)
  constructor
  · change (bakeGraph edge (edgeToll p.1.length) width p.1).1=B.source.1
    rw [P];exact Shape.PreparedRow.baked_source edge (edgeToll (b.points (List.finRange n)).length) width E o
  · intro j;dsimp only [u,fromTreePayload];rw [treeBankRead_val,T]
    let actual:=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (c:=clues o z.2) (xs:=List.finRange n) o
    change (BFSWork.allPairs (member actual j.val).test p.1).1=(B.trees[j.val]).1
    calc _ = (BFSWork.allPairs (member actual j.val).test (b.points (List.finRange n))).1 :=
             congrArg (fun xs=>(BFSWork.allPairs (member actual j.val).test xs).1) P
         _ = _ := by simp only [actual,B,Shape.PreparedRow.rowBank,ForestRead.bake,Vector.getElem_ofFn]
#print axioms fromTreePayload_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


/-! ## SearchStaticBankCosts -/
section
/-! All source and stored tree bank work, including the first copy from
the heterogeneous serial record. The original source probe and selected
tree's distance tests both have physical per-edge prices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n))) (host width:ℕ)
def sourceBankPrice (m host width work:ℕ) :=
  let a:=m^2;let d:=8*treeCap m;let e:=edgeToll m
  let ts:=1+a*(host+d*(width+2)+5+4)+(4*a+1)+4
  let ba:=8*(a+1)^2*(width+2)+(1+a*((3*a+2)*(width+2)+graphBakeBill m d width+4+4))+4
  ts+work+m+(1+m*(2*m+4))+graphBakeBill m e width+ba+12
theorem payload_read_fee (j:Shape.PreparedRow.TreeId (b:=z.2.key) (X:=Fin n)) :
    ((fromTreePayload rows o z hits host width).trees j).2≤
      (3*(Shape.PreparedRow.count (b:=z.2.key) (X:=Fin n)^2)+1)*(width+2)+2 := by
  let b:=z.2.key;let p:=groundPoints b width (n,n+1) rfl
  have E:p.1.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=(congrArg List.length (groundPoints_val ..)).trans
    (listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n)))
  dsimp only [fromTreePayload];apply (treeBankRead_cost ..).trans
  rw [bakeTreeDeck_val,List.length_map,List.length_finRange,(unaryMul_val ..).1]
  change (3*(p.1.length*p.1.length)+1)*(width+2)+2≤_
  rw [E,pow_two]
theorem payload_build_fee (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected)
    (hn:2≤n) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    let b:=z.2.key;let m:=Shape.PreparedRow.count (b:=b) (X:=Fin n)
    (fromTreePayload rows o z hits host width).fee≤sourceBankPrice m host width (groundPoints b width (n,n+1) rfl).2 := by
  intro b m
  let p:=groundPoints b width (n,n+1) rfl;let ts:=unpackTrees b host width hits
  have P:p.1=b.points (List.finRange n):=groundPoints_val ..
  have E:p.1.length=m:=(congrArg List.length P).trans
    (listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n)))
  have T:=unpack_original b (edgeVal (rowEdge rows)) G (List.finRange n) o (clues o z.2) z.2.pegs host width g hg
    List.mem_finRange (by simpa only [Fintype.card_fin] using hn)
  have pay:ts.2≤1+m^2*(host+8*treeCap m*(width+2)+5+4)+(4*m^2+1)+4:=by change (unpackTrees b host width hits).2≤_;rw [F];exact T.2
  have U:=bakeGraph_work (hairProbe rows z.2.pegs o) (edgeToll m) width p.1 E
  have V:=bakeTreeDeck_cost ts.1 p.1 (8*treeCap m) width (m^2) E
  change ts.2+p.2+p.1.length+(unaryMul p.1.length p.1.length).2+
      (bakeGraph _ (edgeToll p.1.length) width p.1).2+
      (bakeTreeDeck _ p.1 (8*treeCap p.1.length) width (unaryMul p.1.length p.1.length).1).2+12≤_
  rw [E,(unaryMul_val ..).1,(unaryMul_val ..).2,←pow_two]
  dsimp only [sourceBankPrice]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right pay _) _) _) U) V) 12
#print axioms payload_build_fee
#print axioms payload_read_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
