import KiwiLean.R412.SearchStaticPayloadSyntax
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type}
attribute [local irreducible] bareCode PriceCase.put
theorem rawProject_value (H:Diagram V E) (Q:RawPredicate h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s) (v:List RawLine) (q:Q m rows o z s v) : rawProject (h:=h) H Q m rows o z s (u,v):=q
theorem imageProject_value (H:Diagram V E) (Q:ImagePredicate H h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s) (v:List RawLine) (q:Q m rows o z s u) : imageProject (h:=h) H Q m rows o z s (u,v):=q
theorem rawProject_out (H:Diagram V E) (Q:RawPredicate h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s×List RawLine) (q:rawProject (h:=h) H Q m rows o z s u) : Q m rows o z s u.2:=q
theorem imageProject_out (H:Diagram V E) (Q:ImagePredicate H h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s×List RawLine) (q:imageProject (h:=h) H Q m rows o z s u) : Q m rows o z s u.1:=q
#print axioms rawProject_value
#print axioms imageProject_out
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
