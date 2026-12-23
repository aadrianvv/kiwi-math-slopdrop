import KiwiLean.R412.SearchTerminalCarrierBins
import KiwiLean.R412.SearchMetadataOrdinalDesk

/-! Connect the pure invariance to the exact paid FinBook that was
built from the emitted typed source, label, and base-edge records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook
open Perturbation.Exact Bump.Exact
variable {X I E A L : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype A]
variable (xs : FinBook X) (ls : FinBook I) (es : FinBook E)

theorem name_carrier (P : Name X E) :
    rename xs es P=Carrier.name xs.equiv.symm es.equiv.symm P := rfl
theorem weights_carrier (W : Weights I X) :
    weights xs ls W=Carrier.labels xs.equiv.symm ls.equiv.symm W := rfl

#print axioms name_carrier
#print axioms weights_carrier
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook
