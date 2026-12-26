import KiwiLean.R007.EGNecessary
import KiwiLean.R007.EGSufficient
/-! Full finite graphicality criterion on the same ordinary partitions
and canonical Durfee arrays as the positive-equivalent statement. -/
set_option autoImplicit false
namespace KiwiLean.R007
open YoungDiagram
theorem graphical_iff_even_cuts (μ:YoungDiagram):IsGraphical μ ↔ Even μ.card ∧ GraphicCuts μ :=
  ⟨even_cuts_of_graph,fun h=>graph_of_even_cuts h.1 h.2⟩
theorem graphical_code_iff (u:DurfeeCode):IsGraphical u.shape ↔
    Even u.area ∧ ∀k≤u.d,cappedMass k u.counts.1+k≤cappedMass k u.counts.2 := by
  rw [graphical_iff_even_cuts,code_card,graphic_cuts_in_arrays]
#print axioms graphical_iff_even_cuts
#print axioms graphical_code_iff
end KiwiLean.R007