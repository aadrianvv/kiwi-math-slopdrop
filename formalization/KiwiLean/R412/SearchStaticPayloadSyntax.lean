import KiwiLean.R412.SearchStaticSourceProvenance
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E]
abbrev RawPredicate (h:ℕ):=∀n:ℕ,Cells n→Fin n→(z:SerialCell h (Fin n))→z.2.key.Script→List RawLine→Prop
abbrev ImagePredicate (H:Diagram V E) (h:ℕ):=∀n:ℕ,Cells n→Fin n→(z:SerialCell h (Fin n))→(s:z.2.key.Script)→PageMeta H z s→Prop
def rawProject (H:Diagram V E) (Q:RawPredicate h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s×List RawLine) : Prop:=Q m rows o z s u.2
def imageProject (H:Diagram V E) (Q:ImagePredicate H h) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s×List RawLine) : Prop:=Q m rows o z s u.1
#print axioms rawProject
#print axioms imageProject
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
