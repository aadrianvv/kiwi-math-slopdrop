import KiwiLean.R412.SearchMetadataSnapshot
import Mathlib.Data.Sigma.Basic
import KiwiLean.R412.SearchMetadataClamp
/-! An emitted page need not retain its prepared row, even to interpret
its key types. Their canonical syntax is certified by equalities in Prop;
casting the actual stored list does not map, rebuild or enumerate it. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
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
omit [Fintype V] [Fintype E] in
theorem hostKeys (K:s.Keys) (forms:List (Fin scr.1.val×Option (b.Palette×FormBox b.Cells))) (sockets:p.SocketDeck)
    (rules:List (b.Cells×Option (b.Nodes×b.Nodes))):(s.withHostCells forms sockets rules).Keys :=
  ⟨K.label,K.column,K.cover,K.points,K.labels,K.axes⟩
def keyAnchor (K:s.Keys) (i:I) : b.Points (X:=Fin n)×ℕ :=
  let a:s.labelName:=cast K.label i
  (a.2.2,s.width+3)
def keyLabelEq (K:s.Keys) : DecidableEq I := K.label.symm ▸ (inferInstance:DecidableEq s.labelName)
def keyColumnEq (K:s.Keys):DecidableEq C := by
  letI : DecidableEq I := s.keyLabelEq K
  let X:=b.Points (X:=Fin n)
  letI : DecidableEq X:=inferInstanceAs (DecidableEq (b.Points (X:=Fin n)))
  letI : (e:b.Cells)→DecidableEq (RulerIndex X I (s.rank e)) := fun e=>inferInstance
  letI : DecidableEq (Σ e:b.Cells,RulerIndex X I (s.rank e)) := Sigma.instDecidableEqSigma
  letI : DecidableEq (PackIndex X I s.degreeMax) := by unfold PackIndex GaugeIndex CoreIndex;infer_instance
  apply cast (congrArg (fun T:Type=>DecidableEq T) K.column.symm)
  change DecidableEq (PackIndex X I s.degreeMax ⊕ Fin (s.degreeMax+1) × (Σ e:b.Cells,RulerIndex X I (s.rank e)))
  infer_instance
def keyedColumn (K:s.Keys) (j:s.columnName) : Fin s.col.length×ℕ := by
  letI : DecidableEq C:=s.keyColumnEq K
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
omit [Fintype V] [Fintype E] in
theorem keyed_fee (K:s.Keys) (j:s.columnName):
    (s.keyedColumn K j).2≤1+s.col.length*(s.width+4)+3 := by
  let _ : DecidableEq C:=s.keyColumnEq K
  exact Nat.add_le_add_right (scanIdx_cost (cast K.column.symm j) s.width s.col) 3
private theorem roundtrip {X Y:Type} (t:X=Y) (x:X):cast t.symm (cast t x)=x := by cases t;rfl
omit [Fintype V] [Fintype E] in
theorem keyed_reads (K:s.Keys) (j:C) [old:DecidableEq C]:
    (s.keyedColumn K (cast K.column j)).1.val=s.col.idxOf j := by
  let eqc:DecidableEq C:=s.keyColumnEq K
  change (@scanIdx C eqc (cast K.column.symm (cast K.column j)) s.width s.col).1=_
  rw [roundtrip]
  exact (congrArg (fun d:DecidableEq C=>(@scanIdx C d j s.width s.col).1) (Subsingleton.elim eqc old)).trans (@scanIdx_val C old j s.width s.col)
#print axioms keyed_reads
#print axioms keyed_fee
end Snapshot
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
