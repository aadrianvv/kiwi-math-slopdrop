import KiwiLean.R412.SearchStaticRecordPaid
import KiwiLean.R412.SearchStaticCaseCharge
section
/-! An actual total per-record rendering algorithm. Failed candidates emit
no LP; successful ones construct the row from physical tag scans, then use
the entire signed-word writer. Only fixed-host advice is nonuniform. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
attribute [local irreducible] acceptedLP cooked physicalGate tagCells useWidth
variable (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script)
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
theorem record_hit (y:(physicalGate H rows o z).1=true) (r:z.2.key.Nodes) (t:TagTable z.2.key n)
    (er:(Executable.rawNodes z.2.key).head?=some r) (et:(tagCells rows o z).1=some t) :
    let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
    emitRecord H rows o z s hr hz G g hits=(some a.charge.1,
      (physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+a.charge.2+3)+8) := by
  let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
  let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
  have K:=record_charge rows o z hits hr hz G g hg hn F r t er et v
  calc emitRecord H rows o z s hr hz G g hits = _ := record_paid H rows o z s hr hz G g hits y r t er et
       _ = (some a.charge.1,(physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+a.charge.2+3)+8) :=
         congrArg (fun q:List RawLine×ℕ=>(some q.1,(physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+q.2+3)+8))
           (K.symm.trans a.chargedWords_eq)
#print axioms record_hit
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
