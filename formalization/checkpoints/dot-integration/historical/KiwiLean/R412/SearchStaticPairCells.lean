import KiwiLean.R412.SearchStaticEmitFields
import KiwiLean.R412.SearchStaticRecordHit
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
universe u
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script) (hr:rows.length≤n^2)
  (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G)
  (hg:G.Connected) (hn:2≤n) (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
attribute [local irreducible] emitFields emitRecord
theorem fieldCell (y:(physicalGate H rows o z).1=true) (r:z.2.key.Nodes) (t:TagTable z.2.key n)
    (er:(Executable.rawNodes z.2.key).head?=some r) (et:(tagCells rows o z).1=some t) :
    let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
    (emitFields H put rows o z s hr hz G g hg hn hits F).1=some (put a s (fieldHost H rows o z hz y) a.d rfl).1 :=
  congrArg Prod.fst (emitFields_hit H put rows o z s hr hz G g hg hn hits F y r t er et)
theorem rawCell (y:(physicalGate H rows o z).1=true) (r:z.2.key.Nodes) (t:TagTable z.2.key n)
    (er:(Executable.rawNodes z.2.key).head?=some r) (et:(tagCells rows o z).1=some t) :
    let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
    (emitRecord H rows o z s hr hz G g hits).1=some a.charge.1 :=
  congrArg Prod.fst (record_hit H rows o z s hr hz G g hg hn hits F y r t er et)
#print axioms fieldCell
#print axioms rawCell
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
