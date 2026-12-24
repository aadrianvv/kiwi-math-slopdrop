import KiwiLean.R412.SearchSolverTransfer
import KiwiLean.R412.SearchInputPivots
import KiwiLean.R412.SearchPhysicalEvidence
import KiwiLean.R412.SearchPhysicalNames
import KiwiLean.R412.SearchPlotNames
import KiwiLean.R412.SearchSheetData
import KiwiLean.R412.SearchSheetTransport
import KiwiLean.R412.SearchPhysicalComparison
import KiwiLean.R412.SearchPhysicalSolver

/-! Every true scaled-geometric row in the common decoder supplies the
genuine LP witness and all chart/forest tests on its own printed names.
The witness is mathematical evidence of feasibility, not part of the
decoder's input, its host advice, or a proposed run. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 8000
open Finset
open scoped Classical
open scoped KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}
variable (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (hg : Represents g G) (ht : ∀ z,w.tag z=P.targetTag z)
  (n : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)
  (hr : ∀ e,(w.scheme o).ruler e=Ruler.fromIndex (n e) ((P.plot g xs o a).scheme.ruler e))

include n hr in
theorem print_ruler (e : P.shape.Cells) :
    (w.scheme o).ruler e=ProjectionAxis.readRuler rfl (n e) ((P.plot g xs o a).scheme.ruler e) :=
  ruler_from_index ((w.scheme o).ruler e) ((P.plot g xs o a).scheme.ruler e) (n e) (hr e)

#print axioms print_ruler

/- The witness is produced for this very printed row, with the same
decoded axes, not a row chosen after the LP returns. -/
include hg ht n hr in
theorem inputs_on_row (hx : ∀ x,x∈xs) :
    let _ : Nonempty (Fin (P.count^2)) := ⟨⟨0,by have := P.card_two; positivity⟩⟩
    let R := w.scheme o
    ∃ (F : Interpolation R.graph P.Z) (T : Host P.Z P.shape.Cells),
        R.sheet.Data F R.b ∧ Nonempty (R.sheet.Transport F T) := by
  intro hi R
  let A := P.plot g xs o a
  let cmp := P.readComparison w o a hg ht n hr
  have M : A.scheme.HasInputs P.Z := P.physical_solver g xs hx o a hg
  exact cmp.read_inputs (P.pinNames w o a n) (P.anchor_exact w o a n hr) (P.forest_exact w o a) rfl n
    (P.print_ruler w o a n hr) M

#print axioms inputs_on_row
end KiwiLean.R412.Routing.Diagram.Search.Physical
