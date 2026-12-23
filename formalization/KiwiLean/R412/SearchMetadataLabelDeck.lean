import KiwiLean.R412.SearchMetadataFlags
import KiwiLean.R412.SearchRawLP
/-! Serialize every active label, its active-bit table and all incidence
bits, preserving the original chronological label order for sparse LPs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
variable {I X E:Type}
structure LabelBits (I X:Type) where
  active:List I
  bits:List (I×Bool)
  point:List ((I×X)×Bool)
def makeLabels (is:List I) (xs:List X) (p:I→Bool×ℕ) (f:I→X→Bool×ℕ) (k:ℕ) :=
  let names:=flagList p k is;let act:=flagCells is p k;let pt:=pairFlagCells is xs f k
  ((⟨names.1,act.1,pt.1⟩:LabelBits I X),names.2+act.2+pt.2+5)
def labelBuildBill (a x c k:ℕ):=
  (1+a*(c+k+4))+(1+a*(c+k+3+4))+
    (ForestMeter.crossCost a x*(k+1)+(1+a*x*(c+k+3+4))+4)+5
theorem makeLabels_cost (is:List I) (xs:List X) (p:I→Bool×ℕ) (f:I→X→Bool×ℕ) (k c:ℕ)
    (P:∀i,(p i).2≤c) (F:∀i x,(f i x).2≤c):
    (makeLabels is xs p f k).2≤labelBuildBill is.length xs.length c k :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (flagList_work p k c P is) (flagCells_fee is p k c P))
    (pairFlag_fee is xs f k c F)) 5
def safeSupport (s:E→X→Bool×ℕ) (e:Option E) (x:X) : Bool×ℕ :=
  match e with | none=>(true,1) | some a=>s a x
variable [DecidableEq X] [DecidableEq I]
def LabelBits.live (l:LabelBits I X) (s:E→X→Bool×ℕ) (k:ℕ) (e:Option E) (p:I×X×X) :=
  let a:=flagRead l.bits k p.1;let u:=flagRead l.point k (p.1,p.2.1);let v:=flagRead l.point k (p.1,p.2.2)
  let x:=safeSupport s e p.2.1;let y:=safeSupport s e p.2.2
  (a.1&&u.1&&x.1&&v.1&&y.1,a.2+u.2+x.2+v.2+y.2+6)
theorem live_none {L:Type} {n:E→ℕ} (T:RawMatrix X I L E n) (l:LabelBits I X) (s:E→X→Bool×ℕ)
    (k:ℕ) (P:∀i,(flagRead l.bits k i).1=true↔i∈T.labels)
    (F:∀i x,(flagRead l.point k (i,x)).1=true↔x∈T.points i) (t:I×X×X):
    (l.live s k none t).1=T.active T.points t := by
  apply Bool.eq_iff_iff.mpr
  simp only [LabelBits.live,safeSupport,Bool.and_eq_true,P,F,RawMatrix.active,decide_eq_true_iff,and_true]
  tauto
theorem live_some {L:Type} {n:E→ℕ} (T:RawMatrix X I L E n) (l:LabelBits I X) (s:E→X→Bool×ℕ)
    (k:ℕ) (P:∀i,(flagRead l.bits k i).1=true↔i∈T.labels)
    (F:∀i x,(flagRead l.point k (i,x)).1=true↔x∈T.points i)
    (S:∀e x,(s e x).1=true↔x∈T.support e) (e:E) (t:I×X×X):
    (l.live s k (some e) t).1=T.active (fun i=>T.points i∩T.support e) t := by
  apply Bool.eq_iff_iff.mpr
  simp only [LabelBits.live,safeSupport,Bool.and_eq_true,P,F,S,RawMatrix.active,decide_eq_true_iff,Finset.mem_inter]
  tauto
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem labelCells_actual (o:X) (hx:∀z,z∈xs) (names:List w.Label) (N:names=w.labelList b.standardWords)
    (p:w.Label→Bool×ℕ) (f:w.Label→b.Points (X:=X)→Bool×ℕ) (k:ℕ)
    (P:∀i,(p i).1=true↔i∈(w.write b.standardWords o).labels)
    (F:∀i x,(f i x).1=true↔x∈(w.write b.standardWords o).points i) :
    let l:=(makeLabels names (b.points xs) p f k).1
    l.active=(w.write b.standardWords o).labels ∧
    (∀i,(flagRead l.bits k i).1=true↔i∈(w.write b.standardWords o).labels) ∧
    ∀i x,(flagRead l.point k (i,x)).1=true↔x∈(w.write b.standardWords o).points i := by
  subst names
  let bank:=rowBank (b:=b) (g:=g) (c:=c) (xs:=xs) o
  have B (i:w.Label): (p i).1=w.labelBit bank i := by
    apply Bool.eq_iff_iff.mpr
    refine (P i).trans ?_
    change i∈(w.labelList b.standardWords).filter _ ↔ _
    rw [List.mem_filter,and_iff_right (w.label_cover hx i)]
  refine ⟨?_,?_,?_⟩
  · change (flagList _ _ _).1=_
    rw [flagList_val]
    exact congrArg (fun z=>(w.labelList b.standardWords).filter z) (funext B)
  · intro i;exact (congrArg (·=true) (flagCells_read _ p k k i (w.label_cover hx i))).to_iff.trans (P i)
  · intro i x;exact (congrArg (·=true) (pairFlag_read _ _ f k k i x (w.label_cover hx i)
      (b.points_complete hx x))).to_iff.trans (F i x)
#print axioms labelCells_actual
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
