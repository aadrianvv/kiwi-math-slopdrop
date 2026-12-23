import KiwiLean.R412.SearchStaticRecoveredRow
set_option autoImplicit false
namespace KiwiLean.R412.Routing
variable {V E X : Type} {H:Diagram V E}
def Code.rationalRows (C:Code X H) := C.order.map (fun i=>(C.problem.rhs i,(List.finRange C.m).map (fun j=>C.problem.row i j)))
#print axioms Code.rationalRows
end KiwiLean.R412.Routing
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run Stretch
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h} {g:Adj X} {xs:List X} {c:b.Clues X}
attribute [local irreducible] listing printedMatrix
theorem codeWords (w:b.PreparedRow g xs c D) (p:Placement H b) (s:b.Script) [Nonempty b.Cells] (o:X) (hx:∀x,x∈xs) :
    let J:=w.listing b.standardPrint hx;let P:=w.printedMatrix b.standardPrint hx o
    (w.toCode p s o hx).rationalRows=J.visit.map (fun v=>(P.rhs v,(List.finRange w.numCols).map (fun j=>P.row v j))) := rfl
#print axioms codeWords
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
