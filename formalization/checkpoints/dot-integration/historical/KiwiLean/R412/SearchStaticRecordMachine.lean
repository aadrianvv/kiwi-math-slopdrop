import KiwiLean.R412.SearchStaticCodeRows
import KiwiLean.R412.SearchStaticCaseRecord
import KiwiLean.R412.SearchStaticPairDispatch
import KiwiLean.R412.SearchStaticRecoveredRow
import KiwiLean.R412.SearchStaticOriginalWords
import KiwiLean.R412.SearchStaticWidthMeter

/-! ## SearchStaticEmitRecord -/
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
def emitRecord (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (scr:z.2.key.Script)
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hits:List (SerialHit h (Fin n))) : Option (List RawLine)×ℕ := by
  let gate:=physicalGate H rows o z
  exact if y:gate.1=true then
    let rt:=tagCells rows o z
    dispatchPair (Executable.rawNodes z.2.key).head? rt.1 (none,gate.2+rt.2+5) fun r t er et=>
      let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z scr hz G g y)
      let C:=realCap rows o z hr hz r t er et v
      let q:=useWidth n (fixedNamePower h) fun d hd=>acceptedLP rows o z v.w t (z.2.key.pegTag r) v.tag d (hd.symm ▸ C) hits
      (some q.1,gate.2+rt.2+q.2+8)
  else (none,gate.2+3)
#print axioms emitRecord
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
