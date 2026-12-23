import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchMetadataClamp
/-! An emitted page need not retain its prepared row, even to interpret
its key types. Their canonical syntax is certified by equalities in Prop;
casting the actual stored list does not map, rebuild or enumerate it. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type}
namespace Snapshot
variable (s:Snapshot b I C p scr n)
def rank (e:b.Cells):ℕ:=(savedCount s.axes s.width e).1
abbrev labelName:= (Σe:b.Cells,Fin (s.rank e+1)) × Fin (s.points.length^2) × b.Points (X:=Fin n)
abbrev columnName:=RawMatrix.Columns (b.Points (X:=Fin n)) I s.rank s.degreeMax
structure Keys : Prop where
  label : I=s.labelName
  column : C=s.columnName
  cover : ∀j:C,j∈s.col
  points : s.points.Nodup ∧ ∀x,x∈s.points
  labels : (s.labels.bits.map Prod.fst).Nodup ∧ ∀i,i∈s.labels.bits.map Prod.fst
  axes : (s.axes.map Prod.fst).Nodup ∧ ∀e,e∈s.axes.map Prod.fst
def withHostCells (forms:List (Fin scr.1.val×Option (b.Palette×FormBox b.Cells))) (sockets:p.SocketDeck)
    (rules:List (b.Cells×Option (b.Nodes×b.Nodes))) := {s with panel:=forms,sockets:=sockets,rulers:=rules}
theorem hostKeys (K:s.Keys) (forms:List (Fin scr.1.val×Option (b.Palette×FormBox b.Cells))) (sockets:p.SocketDeck)
    (rules:List (b.Cells×Option (b.Nodes×b.Nodes))):(s.withHostCells forms sockets rules).Keys :=
  ⟨K.label,K.column,K.cover,K.points,K.labels,K.axes⟩
def keyAnchor (K:s.Keys) (i:I) := ((cast K.label i).2.2,s.width+3)
def keyLabelEq (K:s.Keys) : DecidableEq I := K.label.symm ▸ (inferInstance:DecidableEq s.labelName)
def keyedColumn (K:s.Keys) (j:s.columnName) : Fin s.col.length×ℕ := by
  letI := s.keyLabelEq K
  letI : DecidableEq C:= K.column.symm ▸ (inferInstance:DecidableEq s.columnName)
  let a:=cast K.column.symm j
  let v:=scanIdx a s.width s.col
  have B:v.1<s.col.length:=by rw [scanIdx_val];exact List.idxOf_lt_length_iff.mpr (K.cover a)
  exact (⟨v.1,B⟩,v.2+3)
def keyedBase (K:s.Keys) (j:ℕ) (x y:b.Points (X:=Fin n)) :=
  let v:=clamp s.degreeMax j;let a:=s.keyedColumn K (.inl (.inl (.inl (v.1,x,y))))
  (a.1,v.2+a.2+3)
def keyedExtra (K:s.Keys) (j i:ℕ) (u x y:b.Points (X:=Fin n)) :=
  let v:=clamp s.degreeMax j;let z:=clamp s.degreeMax i
  let a:=s.keyedColumn K (.inl (.inl (.inr (v.1,z.1,u,x,y))))
  (a.1,v.2+z.2+a.2+4)
def keyedStrip (K:s.Keys) (j:Fin (s.degreeMax+1)) (e:b.Cells)
    (r:RulerIndex (b.Points (X:=Fin n)) I (s.rank e)) :=
  s.keyedColumn K (.inr (j,⟨e,r⟩))
theorem keyed_fee (K:s.Keys) (j:s.columnName):
    (s.keyedColumn K j).2≤1+s.col.length*(s.width+4)+3 := by
  letI:=s.keyLabelEq K
  letI : DecidableEq C:= K.column.symm ▸ (inferInstance:DecidableEq s.columnName)
  exact Nat.add_le_add_right (scanIdx_cost (cast K.column.symm j) s.width s.col) 3
private theorem roundtrip {X Y:Type} (t:X=Y) (x:X):cast t.symm (cast t x)=x := by cases t;rfl
theorem keyed_reads (K:s.Keys) (j:C) [DecidableEq C]:
    (s.keyedColumn K (cast K.column j)).1.val=s.col.idxOf j := by
  letI:=s.keyLabelEq K
  let eqc:DecidableEq C:= K.column.symm ▸ (inferInstance:DecidableEq s.columnName)
  have E:eqc=‹DecidableEq C›:=Subsingleton.elim _ _
  change (@scanIdx C eqc (cast K.column.symm (cast K.column j)) s.width s.col).1=_
  rw [roundtrip,E,scanIdx_val]
end Snapshot
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
private theorem firsts_whole {A B:Type} (l:List A) (f:A→B×ℕ) :
    (ForestMeter.wholeList f l).1.map Prod.fst=l := by
  rw [ForestMeter.wholeList_val,List.map_map];exact congrFun List.map_id_fun l
theorem snapshot_keys : IMG.Keys := by
  let b:=z.2.key
  have R:IMG.rank=b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag:=
    funext (savedCount_exact rows o z t base w tag k)
  have T:=snapshot_columns rows o z w t base tag k cap p scr hits
  have F:IMG.points.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [T.1];exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  let cache:=w.groundCache (readNameCounts rows o z w t base tag) k cap
  have L:IMG.labels.bits.map Prod.fst=cache.labels.1:=firsts_whole _ _
  have A:IMG.axes.map Prod.fst=b.standardWords.edges:=firsts_whole _ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Snapshot.labelName;rw [R,F]
  · unfold Snapshot.columnName;rw [R,T.2.2]
  · intro j;rw [T.2.1]
    letI : Printed (b.Points (X:=Fin n)):=Printed.cover (b.points (List.finRange n)) (b.points_complete List.mem_finRange)
    letI : Printed w.Label:=Printed.cover (w.labelList b.standardPrint.word) (w.ordered_label_cover b.standardPrint List.mem_finRange)
    letI : Printed b.Cells:=Printed.cover b.standardPrint.word.edges b.standardPrint.everyEdge
    exact Printed.mem j
  · rw [T.1];exact ⟨points_unique _ _ (List.nodup_finRange n),b.points_complete List.mem_finRange⟩
  · rw [L,cache.label_eq];exact ⟨List.nodup_dedup _,fun i=>List.mem_dedup.mpr (w.label_cover List.mem_finRange i)⟩
  · rw [A];exact ⟨Finset.nodup_toList _,b.standardWords_covers⟩
/-- Agreement at EVERY actual LP column, not just at a valid face. No
costly reindexing of an ordinal or list occurs in the observer. -/
theorem sem_column (j:w.Column) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    (IMG.keyedColumn K (cast K.column j)).1.val=((w.listing z.2.key.standardPrint List.mem_finRange).column j).val := by
  let K:=snapshot_keys rows o z w t base tag k cap p scr hits
  refine (IMG.keyed_reads K j).trans ?_
  rw [(snapshot_columns rows o z w t base tag k cap p scr hits).2.1]
  exact (scanIdx_val j k _).symm.trans ((w.metadataAlphabet_spec z.2.key.standardPrint List.mem_finRange).2 j k)
private theorem cast_payload_point {A B U V X:Type} (t:A=B) (u:U=V)
    (e:A×U×X=B×V×X) (x:A×U×X) : (cast e x).2.2=x.2.2 := by cases t;cases u;rfl
theorem sem_anchor (i:w.Label) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    (IMG.keyAnchor K i).1=i.2.2 := by
  let b:=z.2.key
  have P:IMG.rank=b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag:=
    funext (savedCount_exact rows o z t base w tag k)
  have R:IMG.points.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [(snapshot_columns rows o z w t base tag k cap p scr hits).1]
    exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  exact cast_payload_point (congrArg (fun f:b.Cells→ℕ => (e:b.Cells)×Fin (f e+1)) P.symm)
    (congrArg (fun m:ℕ=>Fin (m^2)) R.symm) _ i
#print axioms sem_column
#print axioms sem_anchor
#print axioms snapshot_keys
#print axioms Snapshot.keyed_reads
#print axioms Snapshot.keyed_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
