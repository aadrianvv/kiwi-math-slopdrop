import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchForestPegWords
import KiwiLean.R412.SearchMetadataPanelForms
import KiwiLean.R412.SearchRawClockTable
import KiwiLean.R412.SearchMetadataFraction
import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchRawDeck
section
/-! ## SearchMetadataSocketDeck -/
/-! Stored socket/split/junction dictionaries. Every non-source index and
all returned label comparisons are fixed by the host advice. Uniformity
uses the actual decoded placement, never a specially chosen good one. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {A B:Type}
noncomputable def hostRows [Fintype A] (f:A→B) : List (A×Option B):=
  Finset.univ.toList.map (fun k=>(k,some (f k)))
def hostQuery [DecidableEq A] (cells:List (A×Option B)) (a:A) := pegRead none a cells
theorem hostQuery_read [Fintype A] [DecidableEq A] (f:A→B) (a:A) :
    (hostQuery (hostRows f) a).1=some (f a) :=
  pegRead_on none (fun k=>some (f k)) _ a (Finset.mem_toList.mpr (Finset.mem_univ _))
theorem hostQuery_cost [Fintype A] [DecidableEq A] (f:A→B) (a:A) :
    (hostQuery (hostRows f) a).2≤3*Fintype.card A+1 := by
  change (pegRead none a (hostRows f)).2≤_
  have L:(hostRows f).length=Fintype.card A:=by simp only [hostRows,List.length_map,Finset.length_toList,Finset.card_univ]
  exact (pegRead_work none a (hostRows f)).trans (by rw [L])
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Placement
open StaticMeter
open scoped Classical
noncomputable section
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h:ℕ} {b:Shape h} (p:Placement H b)
/-- This is finite before the source graph is known. The constructor
below binds every typed field to materialized rows of this one finite table. -/
structure SocketDeck where
  port:List ((b.Cells×b.Nodes)×Option Bool)
  closed:List (b.Cells×Option Bool)
  piece:List (b.Cells×Option p.split.Gap)
  mark:List (p.Y×Option (b.Nodes ⊕ p.Fresh))
  ends:List (p.split.Gap×Option (p.Y×p.Y))
  gap:List (p.split.Gap×Option ((b.Nodes⊕p.Fresh)×(b.Nodes⊕p.Fresh)))
  flip:List (p.split.Gap×Option Bool)
  inner:List (E×Option (List p.Y))
  vertex:List (V×Option p.Y)
def socketDeck : p.SocketDeck :=
  let s:=Shape.PreparedRow.standardSockets p
  let d:=p.split.diagram.turn p.flip
  ⟨hostRows (fun u:b.Cells×b.Nodes=>s.peg u.1 u.2),hostRows s.closed,
   hostRows (fun e=>p.install.edge e),hostRows p.mark,hostRows (fun f=>(d.src f,d.dst f)),
   hostRows (fun f=>(s.fromGap f,s.toGap f)),hostRows p.flip,hostRows p.split.inner,
   hostRows (fun v=>p.split.vertex v)⟩
theorem socketDeck_read (e:b.Cells) (n:b.Nodes) (y:p.Y) (f:p.split.Gap) (i:E) (v:V) :
    let s:=Shape.PreparedRow.standardSockets p
    let a:=p.socketDeck
    (hostQuery a.port (e,n)).1=some (s.peg e n) ∧ (hostQuery a.closed e).1=some (s.closed e) ∧
    (hostQuery a.piece e).1=some (p.install.edge e) ∧ (hostQuery a.mark y).1=some (p.mark y) ∧
    (hostQuery a.ends f).1=some ((p.split.diagram.turn p.flip).src f,(p.split.diagram.turn p.flip).dst f) ∧
    (hostQuery a.gap f).1=some (s.fromGap f,s.toGap f) ∧ (hostQuery a.flip f).1=some (p.flip f) ∧
    (hostQuery a.inner i).1=some (p.split.inner i) ∧ (hostQuery a.vertex v).1=some (p.split.vertex v) := by
  simp only [socketDeck,hostQuery_read,and_self]
theorem socketDeck_budget (hp:placementBook H b=some p) (e:b.Cells) (n:b.Nodes) (y:p.Y)
    (f:p.split.Gap) (i:E) (v:V) :
    let a:=p.socketDeck
    (hostQuery a.port (e,n)).2+(hostQuery a.closed e).2+(hostQuery a.piece e).2+
      (hostQuery a.mark y).2+(hostQuery a.ends f).2+(hostQuery a.gap f).2+
      (hostQuery a.flip f).2+(hostQuery a.inner i).2+(hostQuery a.vertex v).2 ≤
        (3*(bookSize H h)^2+1)+8*(3*bookSize H h+1) := by
  let c:=bookSize H h
  have B:=book_bounded H b hp
  unfold entries at B
  have be:Fintype.card b.Cells≤c:=by dsimp only [c];omega
  have bn:Fintype.card b.Nodes≤c:=by dsimp only [c];omega
  have byy:Fintype.card p.Y≤c:=by dsimp only [c];omega
  have bf:Fintype.card p.split.Gap≤c:=by dsimp only [c];omega
  have bi:Fintype.card E≤c:=by dsimp only [c];omega
  have bv:Fintype.card V≤c:=by dsimp only [c];omega
  let s:=Shape.PreparedRow.standardSockets p;let d:=p.split.diagram.turn p.flip
  have A:=hostQuery_cost (fun u:b.Cells×b.Nodes=>s.peg u.1 u.2) (e,n)
  have C:=hostQuery_cost s.closed e
  have P:=hostQuery_cost (fun e=>p.install.edge e) e
  have Y:=hostQuery_cost p.mark y
  have F:=hostQuery_cost (fun f=>(d.src f,d.dst f)) f
  have G:=hostQuery_cost (fun f=>(s.fromGap f,s.toGap f)) f
  have L:=hostQuery_cost p.flip f
  have I:=hostQuery_cost p.split.inner i
  have V:=hostQuery_cost (fun v=>p.split.vertex v) v
  rw [Fintype.card_prod] at A
  have M:Fintype.card b.Cells*Fintype.card b.Nodes≤c^2:=by rw [pow_two];exact Nat.mul_le_mul be bn
  dsimp only [socketDeck]
  change _≤(3*c^2+1)+8*(3*c+1)
  dsimp only [s,d] at A C F G
  omega
#print axioms socketDeck_read
#print axioms socketDeck_budget
end
end KiwiLean.R412.Routing.Diagram.Search.Placement
end

section
/-! ## SearchMetadataScriptTable -/
/-! An actual frozen list for the *whole script*. Entries are addressed
by their original ordinal even when two legal forms are identical; no
schema callback (and no enumeration of source vertices) is used to
retrieve chart topology at run time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter Perturbation.Exact
variable {B E X:Type} {v e l cap:ℕ}
abbrev FormBox (E:Type):=Σn:ℕ,Σm:ℕ,Σk:ℕ,FormCells E n m k
noncomputable def sealForm (a:PanelForms.SafeForm E v e l): FormBox E :=
  ⟨a.val.1.val,a.val.2.1.val,a.val.2.2.1.val,freezeForm a.val.2.2.2⟩
noncomputable def panelTable (p:PanelForms.Script B E v e l cap) :=
  rows1 (fun j:Fin p.1.val=>some ((p.2 j).1,sealForm (p.2 j).2))
def storedForm {m:ℕ} (a:List (Fin m×Option (B×FormBox E))) (u:ℕ) (j:Fin m) :=
  let v:=pegRead none j a;(v.1,v.2*(u+1)+4)
theorem storedForm_spec (p:PanelForms.Script B E v e l cap) (u:ℕ) (j:Fin p.1.val):
    (storedForm (panelTable p) u j).1=some ((p.2 j).1,sealForm (p.2 j).2) ∧
    (storedForm (panelTable p) u j).2≤(3*cap+1)*(u+1)+4 := by
  let f:=fun j:Fin p.1.val=>some ((p.2 j).1,sealForm (p.2 j).2)
  have PE: (pegRead none j (panelTable p)).2≤3*p.1.val+1 :=by
    change (pegRead none j (rows1 f)).2≤_
    exact (rows1_cost f none j).trans (by rw [Fintype.card_fin])
  have C:p.1.val≤cap:=Nat.le_of_lt_succ p.1.isLt
  have K:(pegRead none j (panelTable p)).2≤3*cap+1:=PE.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 C) _)
  exact ⟨rows1_read f none j,Nat.add_le_add_right (Nat.mul_le_mul_right _ K) 4⟩
def openBox [DecidableEq B] (tag:X→B×ℕ) (u:ℕ) (box:B×FormBox E): Name X E :=
  PanelForms.interpret (thawForm box.2.2.2.2) (fun x=>(tagTest tag box.1 x u).1)
theorem openTable_eq [DecidableEq B] (p:PanelForms.Script B E v e l cap) (tag:X→B×ℕ) (u:ℕ) (j:Fin p.1.val) :
    (storedForm (panelTable p) u j).1.map (openBox tag u)=some (PanelForms.selector p (fun x=>(tag x).1) j) := by
  rw [(storedForm_spec p u j).1,Option.map_some]
  exact congrArg some (physicalName_spec p tag u j)
theorem all_fields_bill (a:PanelForms.SafeForm E v e l) (i:Fin a.val.2.1.val)
    (x:Fin a.val.1.val) (j:Fin a.val.2.2.1.val):
    let q:=(sealForm a).2.2.2
    (pegRead false (i,x) q.side).2+(pegRead q.root i q.u).2+(pegRead q.root i q.v).2+
      (pegRead q.firstEdge i q.base).2+(pegRead false i q.reverse).2+
      (pegRead false i q.back).2+(pegRead false i q.front).2+(pegRead q.root j q.leaf).2 ≤
      (3*(e*v)+1)+6*(3*e+1)+(3*l+1) := by
  have K:=freezeForm_cost a.val.2.2.2 i x j
  have V:a.val.1.val≤v:=Nat.le_of_lt_succ a.val.1.isLt
  have E:a.val.2.1.val≤e:=Nat.le_of_lt_succ a.val.2.1.isLt
  have L:a.val.2.2.1.val≤l:=Nat.le_of_lt_succ a.val.2.2.1.isLt
  exact K.trans (by gcongr)
#print axioms storedForm_spec
#print axioms openTable_eq
#print axioms all_fields_bill
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end

section
/-! ## SearchMetadataRuleEnds -/
/-! Read the immutable host's ruler endpoints as actual augmented vertex
names. The drawing's declared right endpoint is distinguished from the
clock's logical last site (read by savedRight). -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open StaticMeter ForestMeter Adaptive
variable {h:ℕ} (b:Shape h) {X:Type}
noncomputable def ruleEnds := hostRows (fun e:b.Cells=>(b.ruledFrom e,b.ruledTo e))
def endpoint (a:List (b.Cells×Option (b.Nodes×b.Nodes))) (o:X) (k:ℕ) (end_:Bool) (e:b.Cells):
    b.Points (X:=X)×ℕ :=
  let v:=hostQuery a e
  let t:=v.1.map (fun p=>Sum.inr (if end_ then p.2 else p.1))
  (t.getD (.inl o),v.2*(k+1)+5)
theorem endpoint_reads (o:X) (k:ℕ) (e:b.Cells):
    (b.endpoint b.ruleEnds o k false e).1=.inr (b.ruledFrom e) ∧
    (b.endpoint b.ruleEnds o k true e).1=.inr (b.ruledTo e) := by
  simp only [endpoint,ruleEnds,hostQuery_read,Option.map_some,Option.getD_some,Bool.false_eq_true,ite_false,ite_true,and_self]
theorem endpoint_fee (o:X) (k:ℕ) (q:Bool) (e:b.Cells):
    (b.endpoint b.ruleEnds o k q e).2≤(3*Fintype.card b.Cells+1)*(k+1)+5 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (hostQuery_cost (fun e:b.Cells=>(b.ruledFrom e,b.ruledTo e)) e)) 5
#print axioms endpoint_reads
#print axioms endpoint_fee
end KiwiLean.R412.Routing.Diagram.Search.Shape
end

section
/-! ## SearchMetadataBlueprint -/
/-! Bind the drawing Blueprint's fields to the *actual* emitted row.
Missing-table fallbacks are irrelevant by the typed lookup proofs; a source
point never triggers a junction lookup. These are immutable before y. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.Placement
open StaticMeter Adaptive
open scoped Classical
noncomputable section
variable {V E X:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h:ℕ} {b:Shape h} (p:Placement H b)
def printedPort (s:p.SocketDeck) (k:ℕ) (e:b.Cells) (x:b.Points (X:=X)):Bool×ℕ:=
  match x with
  | .inl _=>(false,2)
  | .inr v=>let t:=hostQuery s.port (e,v);(t.1.getD false,t.2*(k+1)+4)
def printedCovered (s:p.SocketDeck) (k:ℕ) (e:b.Cells) :=
  let t:=hostQuery s.closed e;(t.1.getD false,t.2*(k+1)+4)
def printedPiece (s:p.SocketDeck) (k:ℕ) (e:b.Cells) :=
  let t:=hostQuery s.piece e;(t.1,t.2*(k+1)+4)
def printedVertex (s:p.SocketDeck) (k:ℕ) (y:p.Y) : Option (b.Points (X:=X)⊕p.Fresh)×ℕ :=
  let t:=hostQuery s.mark y;(t.1.map (Sum.map Sum.inr id),t.2*(k+1)+5)
def printedEnds (s:p.SocketDeck) (k:ℕ) (f:p.split.Gap) :
    Option ((b.Points (X:=X)⊕p.Fresh)×(b.Points (X:=X)⊕p.Fresh))×ℕ :=
  let t:=hostQuery s.gap f;(t.1.map (fun q=>(Sum.map Sum.inr id q.1,Sum.map Sum.inr id q.2)),t.2*(k+1)+7)
theorem fieldReads (k:ℕ) (e:b.Cells) (v:p.Y) (f:p.split.Gap) (x:b.Points (X:=X)):
    (p.printedPort p.socketDeck k e x).1=Sum.elim (fun _=>false) ((Shape.PreparedRow.standardSockets p).peg e) x ∧
    (p.printedCovered p.socketDeck k e).1=(Shape.PreparedRow.standardSockets p).closed e ∧
    (p.printedPiece p.socketDeck k e).1=some (p.install.edge e) ∧
    (p.printedVertex (X:=X) p.socketDeck k v).1=some (p.onSource v) ∧
    (p.printedEnds (X:=X) p.socketDeck k f).1=some (p.srcSocket f,p.dstSocket f) := by
  cases x <;>simp only [printedPort,printedCovered,printedPiece,printedVertex,printedEnds,socketDeck,
    hostQuery_read,Option.getD_some,Option.map_some,Sum.elim_inl,Sum.elim_inr]
  all_goals exact ⟨trivial,trivial,trivial,rfl,rfl⟩
end
end KiwiLean.R412.Routing.Diagram.Search.Placement
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter Markers Spread Stretch.Cone.Run BitWork Perturbation.Exact
open scoped Classical
noncomputable section
variable {V E X:Type} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {H:Diagram V E}
  {h D:ℕ} {b:Shape h} {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem blueprint_host (p:Placement H b) (scr:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) (k:ℕ)
    (e:b.Cells) (v:p.Y) (f:p.split.Gap) (x:b.Points (X:=X)):
    let C:=w.toCode p scr o hx
    (p.printedPort p.socketDeck k e x).1=C.print.port e x ∧
    (p.printedCovered p.socketDeck k e).1=C.print.closed e ∧
    (p.printedPiece p.socketDeck k e).1=some (C.print.piece e) ∧
    (p.printedVertex (X:=X) p.socketDeck k v).1=some (C.vertex v) ∧
    (p.printedEnds (X:=X) p.socketDeck k f).1=some (C.print.src f,C.print.dst f) :=
  p.fieldReads k e v f x
omit [Fintype V] [Fintype E] in
theorem blueprint_dynamic_free (p:Placement H b) (scr:b.Script) [Nonempty b.Cells]
    (o:X) (hx:∀x,x∈xs) (k:ℕ) (tag:b.Points (X:=X)→b.Palette×ℕ) (T:∀z,(tag z).1=w.tag z)
    (src:ForestRead.Store (b.Points (X:=X))) (S:src=(rowBank (b:=b) (c:=c) (g:=g) (xs:=xs) o).source.1)
    (j:Pick scr) (a:Test (X:=X) scr) (e:b.Cells) (x y:b.Points (X:=X)) (v:X):
    let C:=w.toCode p scr o hx
    physicalName scr tag k j=C.print.name j ∧ physicalName scr tag k a.1=C.chart.names a ∧
    (distCell src k x y).1=C.print.d x y ∧
    Sum.inr (b.ruledFrom e)=C.print.left e ∧ Sum.inr (b.ruledTo e)=C.print.right e ∧
    Sum.inl (Sum.inl v)=C.includeV v ∧ b.standardWords.edges=C.print.edges ∧
    (ForestMeter.physicalRange scr.1.val).1=C.print.picks := by
  have P j:= (physicalName_spec scr tag k j).trans (congrArg (fun t=>PanelForms.selector scr t j) (funext T))
  exact ⟨P j,P a.1,by rw [distCell_val,S];rfl,rfl,rfl,rfl,rfl,ForestMeter.physicalRange_val _⟩
#print axioms blueprint_host
#print axioms blueprint_dynamic_free
end
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
end
