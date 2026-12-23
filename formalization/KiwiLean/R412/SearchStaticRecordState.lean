import KiwiLean.R412.SearchStaticRecordMachine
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
attribute [local irreducible] acceptedLP useWidth physicalGate cooked tagCells
theorem emitted_state (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (scr:z.2.key.Script)
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hits:List (SerialHit h (Fin n))) :
    (emitRecord H rows o z scr hr hz G g hits).1.isSome=(program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange
      ⟨serialMean o z,scr⟩).isSome := by
  have U:=Bool.eq_iff_iff.mpr (physical_gate_exact H rows o z hz scr G g)
  rw [←U]
  by_cases P:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z scr hz G g P
    obtain ⟨r,t,R,T,_⟩:=accepted_tags rows o z w W
    simp only [emitRecord,dite_eq_left P,dispatchPair_hit R T,Option.isSome_some]
    exact P.symm
  · have F: (physicalGate H rows o z).1=false:=Bool.eq_false_iff.mpr P
    simp only [emitRecord,dite_eq_right P,Option.isSome_none]
    exact F.symm
#print axioms emitted_state
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
