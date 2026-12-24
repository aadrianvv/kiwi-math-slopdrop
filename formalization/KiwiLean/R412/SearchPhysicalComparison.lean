import KiwiLean.R412.SearchPhysicalEvidence
import KiwiLean.R412.SearchLocalComparison
import KiwiLean.R412.SearchPlotNames

/-! The two LP schemes arise on literally the same augmented graph. Chart
names and ray names may differ, but the site, tree and anchor witnesses
all commute with the explicit printed bijections. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 12000
open scoped KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}
  (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (hg : Represents g G) (ht : ∀ z,w.tag z=P.targetTag z)
  (n : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)
  (hr : ∀ e,(w.scheme o).ruler e=Ruler.fromIndex (n e) ((P.plot g xs o a).scheme.ruler e))

private theorem sameReads {Y : Type} {m k : ℕ} {u : ℝ} (q : Ruler Y m u) (v : Ruler Y k u)
    (h : m=k) (hr : q=Ruler.fromIndex h v) : Ruler.SameRead q v :=
  Ruler.SameRead.by_cast q (v := v) h hr

include n hr in
theorem read_actual (e : P.shape.Cells) :
    Ruler.SameRead ((w.scheme o).ruler e) ((P.plot g xs o a).scheme.ruler e) :=
  sameReads ((w.scheme o).ruler e) ((P.plot g xs o a).scheme.ruler e) (n e) (hr e)

#print axioms read_actual

include hg ht n hr in
theorem readComparison :
    Scheme.LocalComparison (w.scheme o) (P.plot g xs o a).scheme P.colourEquiv P.rayEquiv := by
  constructor
  · exact P.graph_exact w o a hg
  · exact P.aux_exact w o a
  · exact P.support_exact w o a ht
  · exact P.plan_exact w o a ht
  · exact P.read_actual w o a n hr
  · rfl
  · rfl
  · rfl

#print axioms readComparison
end KiwiLean.R412.Routing.Diagram.Search.Physical
