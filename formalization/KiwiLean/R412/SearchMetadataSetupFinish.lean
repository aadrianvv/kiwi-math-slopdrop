import KiwiLean.R412.SearchMetadataFinishArrays
import KiwiLean.R412.SearchMetadataVerifierSlots
import KiwiLean.R412.SearchMetadataBlueWire
/-! Genuine physical constructor of all terminal arrays. It combines
the image's saved rule/socket tape and its two finite source orderings
with the fixed verifier's placement. It accepts different dependent
placement witnesses at this interface and never casts one into the
other during execution. The pre-input shelf read proves agreement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
open scoped Classical
noncomputable section
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h} {p p':Placement H b}
  (a:VerifierBooks p) (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k:ℕ)
  (rules:List (b.Cells×Option (b.Nodes×b.Nodes))) (sockets:p'.SocketDeck) (o:Fin n)
def edgeCellAt (i:es.Id):EdgeCell xs.data.length a.gaps.data.length×ℕ :=
  let l:=planTip xs es k rules o false i;let r:=planTip xs es k rules o true i
  let c:=planClosed es k sockets i;let p:=a.pieceAt es k i
  (⟨l.1,r.1,c.1,p.1⟩,l.2+r.2+c.2+p.2+6)
def gapCellAt (i:a.gaps.Id):GapCell xs.data.length a.fresh.data.length a.verts.data.length×ℕ :=
  let ends:=a.splitEnds.atId k i;let l:=a.nodeAt xs k ends.1.1;let r:=a.nodeAt xs k ends.1.2
  (⟨l.1,r.1,ends.1.1,ends.1.2⟩,ends.2+l.2+r.2+7)
def setupFinish := fillFinish k (edgeCellAt a xs es k rules sockets o) (gapCellAt a xs k)
  (a.nodeAt xs k) (fun u:Fin n=>a.sourceAt xs k u)
def getCap (d k:ℕ):=(3*d+2)*(k+1)+k+3
def addressCap (d k:ℕ):=1+d*(k+4)+3
def tipCap (e r x k:ℕ):=getCap e k+((3*r+1)*(k+1)+5)+addressCap x k+5
def planCellBill (e r x cs h k:ℕ):=
  tipCap e r x k+tipCap e r x k+(getCap e k+((3*cs+1)*(k+1)+4)+3)+
    (getCap e k+addressCap h k+getCap h k+5)+6
def nodeBill (y x k:ℕ):=getCap y k+(addressCap x k+k+4)+4
def cutCellBill (f y x k:ℕ):=getCap f k+nodeBill y x k+nodeBill y x k+7
theorem edgeCellAt_fee (i:es.Id):
    (edgeCellAt a xs es k rules sockets o i).2≤
      planCellBill es.data.length rules.length xs.data.length sockets.closed.length a.cells.data.length k := by
  have C:(p'.printedCovered sockets k (es.fetch k i).1).2≤(3*sockets.closed.length+1)*(k+1)+4:=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (ForestMeter.pegRead_work none _ sockets.closed)) 4
  have P:(planClosed es k sockets i).2≤getCap es.data.length k+((3*sockets.closed.length+1)*(k+1)+4)+3 :=
    Nat.add_le_add_right (Nat.add_le_add (es.fetch_spec ..).2 C) 3
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (planTip_fee xs es k rules o false i) (planTip_fee xs es k rules o true i)) P)
    (a.pieceAt_le es k i)) 6
theorem gapCellAt_fee (i:a.gaps.Id):
    (gapCellAt a xs k i).2≤cutCellBill a.gaps.data.length a.verts.data.length xs.data.length k :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (a.splitEnds.atId_fee k i) (a.nodeAt_le xs k _))
    (a.nodeAt_le xs k _)) 7
theorem setupFinish_fee :
    (setupFinish a xs es k rules sockets o).2≤fillBill es.data.length a.gaps.data.length a.verts.data.length n k
      (planCellBill es.data.length rules.length xs.data.length sockets.closed.length a.cells.data.length k)
      (cutCellBill a.gaps.data.length a.verts.data.length xs.data.length k)
      (nodeBill a.verts.data.length xs.data.length k) (addressCap xs.data.length k+3) :=
  fillFinish_fee k _ _ _ _ _ _ _ _ (edgeCellAt_fee a xs es k rules sockets o) (gapCellAt_fee a xs k)
    (a.nodeAt_le xs k) (fun u=>(a.sourceAt_read xs k u).2)
#print axioms edgeCellAt_fee
#print axioms gapCellAt_fee
#print axioms setupFinish_fee
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
