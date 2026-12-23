import KiwiLean.R412.SearchPlotBase
import KiwiLean.R412.SearchPhysicalCap
import KiwiLean.R412.SearchPlotNames
import KiwiLean.R412.SearchTerrainInputs

/-! The bounded physical chart produces actual LP data and a transport
witness before any choice of column order, solving oracle or random
clock. The interpolation and host here are the original physical ones. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 210000
open Finset
open scoped Classical
open scoped KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Markers Stretch.Cone.Run Perturbation Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

theorem physical_solver (g : Adj X) (xs : List X) (hx : ∀ x,x ∈ xs) (o : X) (a : P.run.oriented.Rails)
    (hg : Represents g G) :
    let _ : Nonempty (Fin (P.count^2)) := ⟨⟨0,by have := P.card_two; positivity⟩⟩
    let A := P.plot g xs o a
    ∃ (F : Interpolation A.scheme.graph P.Z) (T : Host P.Z P.shape.Cells),
      A.scheme.sheet.Data F A.scheme.b ∧ Nonempty (A.scheme.sheet.Transport F T) := by
  intro hi A
  let : Nonempty (Diagram.Cells P.short) := A.ready.nonempty
  have cap : Fintype.card (Posts.TraceSlots P.diagram P.w P.short) ≤ A.b := P.trackCount
  exact A.actual_bundle P.run.indexed cap (P.forest_valid hg hx o a).1
    (Stretch.allowance_pos P.card_two) inferInstance inferInstance

#print axioms physical_solver
end KiwiLean.R412.Routing.Diagram.Search.Physical
