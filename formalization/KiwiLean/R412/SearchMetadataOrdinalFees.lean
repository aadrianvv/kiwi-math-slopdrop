import KiwiLean.R412.SearchMetadataOrdinalMask
import KiwiLean.R412.SearchMetadataBlueWire
/-! Per-query work for the finite fields used by the terminal
chart/drawing reader. A label, point or port lookup is not a free
dependent function application: each traverses a real stored list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type}
namespace Snapshot
variable (s:Snapshot b I C p scr n) (K:s.Keys) (d:OrdinalPage (b.Points (X:=Fin n)) I b.Cells)
theorem ordinalActiveFee (i:d.ls.Id):
    (s.ordinalActive K d i).2≤fetchFee d.ls.data.length s.width+
      ((3*s.labels.bits.length+1)*(s.width+1)+3)+3:=by
  let _ : DecidableEq I:=s.keyLabelEq K
  exact Nat.add_le_add_right (Nat.add_le_add (d.ls.fetch_spec s.width i).2
    (flagRead_fee s.labels.bits s.width (d.ls.fetch s.width i).1)) 3
theorem ordinalPointFee (i:d.ls.Id) (x:d.xs.Id):
    (s.ordinalPoint K d i x).2≤fetchFee d.ls.data.length s.width+fetchFee d.xs.data.length s.width+
      ((3*s.labels.point.length+1)*(s.width+1)+3)+4:=by
  let _ : DecidableEq I:=s.keyLabelEq K
  let _ : DecidableEq (b.Points (X:=Fin n)):=inferInstanceAs (DecidableEq (Fin n ⊕ b.Nodes))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (d.ls.fetch_spec s.width i).2
    (d.xs.fetch_spec s.width x).2) (flagRead_fee s.labels.point s.width ((d.ls.fetch s.width i).1,(d.xs.fetch s.width x).1))) 4
end Snapshot
theorem planPortFee (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k:ℕ) (s:p.SocketDeck) (e:es.Id) (x:xs.Id):
    (planPort xs es k s e x).2≤Snapshot.fetchFee xs.data.length k+Snapshot.fetchFee es.data.length k+
      ((3*s.port.length+1)*(k+1)+4)+4:=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (xs.fetch_spec k x).2 (es.fetch_spec k e).2)
    (socketPort_fees k s (es.fetch k e).1 (xs.fetch k x).1).1) 4
#print axioms Snapshot.ordinalActiveFee
#print axioms Snapshot.ordinalPointFee
#print axioms planPortFee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
