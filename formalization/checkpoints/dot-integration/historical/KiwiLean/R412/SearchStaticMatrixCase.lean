import KiwiLean.R412.SearchStaticTrueMatrix
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 80000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
omit [Fintype V] [Fintype E] in
theorem matrixCell_mk (H:Diagram V E) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s) (r:List RawLine)
    (ok:matrixClaim (h:=h) H (edgeVal (rowEdge rows)) o ⟨serialMean o z,s⟩ r) : matrixCell (h:=h) H m rows o z s (u,r):=ok
attribute [local irreducible] matrixCell matrixClaim PriceCase.put
set_option maxHeartbeats 3500 in
theorem pageLabel {k:ℕ} (H:Diagram V E) (a:PriceCase h k) (s:a.z.2.key.Script) (host:HostPass H a.z.2.key)
    (W:a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w):
    matrixCell H a.n a.rows a.o a.z s ((a.put H s host a.d rfl).1,a.charge.1) := by
  obtain ⟨p,hp⟩:=host.1
  let : Nonempty a.z.2.key.Cells:=host.2
  exact matrixCell_mk (h:=h) H a.n a.rows a.o a.z s (a.put H s host a.d rfl).1 a.charge.1 (programLabel (h:=h) H a s p hp W)
#print axioms pageLabel
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
