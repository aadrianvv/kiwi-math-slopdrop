import KiwiLean.R412.SearchPhysicalJunctions
import KiwiLean.R412.SearchRawSigns
import KiwiLean.R412.SearchPlotNames
import KiwiLean.R412.SearchHostSockets
import KiwiLean.R412.SearchPlotBase

/-! Port recognition and closure of a printed edge depend only on the
incidence graph, even though the old semantics identified a port by
existence of a witness in a cut tree. The auxiliary vertex embedding into
the actual source graph is `Sum.inr`, so the flags agree on old vertices too. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
open scoped KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]
  (g : Adj X) (xs : List X) (o : X) (a : P.run.oriented.Rails)

theorem port_read (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    P.shape.portBit e z=true ↔ (P.plot g xs o a).actualJunctions.onPort e z := by
  rw [P.shape.portBit_exact,(P.plot g xs o a).onPort_actual]
  rw [P.skeleton_exact]
  simp only [P.oriented_port]

theorem close_read (e : P.shape.Cells) :
    P.shape.junctionBit (P.shape.ruledTo e)=(P.plot g xs o a).actualPorts.internal e := by
  apply Bool.eq_iff_iff.mpr
  rw [P.shape.junctionBit_exact]
  change _ ↔ decide ((P.board.turn P.board.turnAtLeaf).junction ((P.board.turn P.board.turnAtLeaf).dst e))=true
  rw [decide_eq_true_iff,P.skeleton_exact,(P.orientedEnds e).2]
  
#print axioms port_read
#print axioms close_read
end KiwiLean.R412.Routing.Diagram.Search.Physical
