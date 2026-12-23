import KiwiLean.R412.SearchNormalizedLPInput
import KiwiLean.R412.SearchStaticCodeRows
/-! ## SearchStaticEmitCorrect -/
section
/-! Observe the actual emitted Code through a homogeneous rational matrix,
so that even rows with very different dependent alphabets can be compared.
The check makes no feasibility assumption on any accepted code. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter StaticMeter BitWork
variable {h n:ℕ} {V E X:Type} {H:Diagram V E}
def wordsRead (r:List RawLine) := r.map (fun z=>(z.rhs.read,z.cells.map Fraction.read))
namespace StaticMeter
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.toCode Code.rationalRows
theorem prepared_view [Fintype X] [DecidableEq X] (g:Adj X) (o:X) (xs:List X) (all:∀x,x∈xs) (i:Input h X)
    (w:i.1.2.1.PreparedRow g xs i.1.2.2 i.1.1.val) (W:i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val=some w)
    (C:Code X H) (yes:program (H₀:=H) g o xs all i=some C) :
    let b:=i.1.2.1;let J:=w.listing b.standardPrint all;let P:=w.printedMatrix b.standardPrint all o
    C.rationalRows=J.visit.map (fun v=>(P.rhs v,(List.finRange w.numCols).map (fun j=>P.row v j))) := by
  classical
  cases K:placementBook H i.1.2.1 with
  | none=>
    simp only [program,K] at yes
    cases (show (none:Option (Code X H))=some C from yes)
  | some p=>
    by_cases Q:Nonempty i.1.2.1.Cells
    · let _ : Nonempty i.1.2.1.Cells:=Q
      have U:program (H₀:=H) g o xs all i=some (w.toCode p i.2 o all):=by simp only [program,K,dite_eq_left Q,W];rfl
      exact (congrArg Code.rationalRows (Option.some.inj (yes.symm.trans U))).trans (w.codeWords p i.2 o all)
    · simp only [program,K,dite_eq_right Q] at yes
      cases (show (none:Option (Code X H))=some C from yes)
#print axioms prepared_view
end StaticMeter
end KiwiLean.R412.Routing.Diagram.Search
end
