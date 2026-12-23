import KiwiLean.R412.SearchMetadataSocketDeck
import KiwiLean.R412.SearchMetadataPanelForms
import KiwiLean.R412.SearchMetadataFraction
import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchRawDeck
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
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end
end KiwiLean.R412.Routing.Diagram.Search.Placement
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter Markers Spread Stretch.Cone.Run BitWork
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
