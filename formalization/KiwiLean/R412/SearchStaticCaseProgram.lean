import KiwiLean.R412.SearchStaticProgramView
import KiwiLean.R412.SearchStaticOriginalWords
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n k:ℕ} {V E:Type} {H:Diagram V E}
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.toCode Code.rationalRows
theorem accepted_program_at (g:Adj (Fin n)) (o:Fin n) (i:Input h (Fin n))
    (p:Placement H i.1.2.1) (place:placementBook H i.1.2.1=some p) [has:Nonempty i.1.2.1.Cells]
    (w:i.1.2.1.PreparedRow g (List.finRange n) i.1.2.2 i.1.1.val)
    (row:i.1.2.1.prepareRow g (List.finRange n) i.1.2.2 i.1.1.val=some w) :
    program (H₀:=H) g o (List.finRange n) List.mem_finRange i=some (w.toCode p i.2 o List.mem_finRange) := by
  simp only [program,place,dite_eq_left has,row];rfl
theorem PriceCase.case_code_rows (a:PriceCase h k) (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells] :
    wordsRead a.charge.1=(a.w.toCode p s a.o List.mem_finRange).rationalRows := by
  let J:=a.w.listing a.z.2.key.standardPrint List.mem_finRange
  let P:=a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
  let M:=J.visit.map (fun v=>(P.rhs v,(List.finRange a.w.numCols).map (fun j=>P.row v j)))
  have orig:wordsRead a.charge.1=M:=a.actual_words
  exact orig.trans (a.w.codeWords p s a.o List.mem_finRange).symm
#print axioms accepted_program_at
#print axioms PriceCase.case_code_rows
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
