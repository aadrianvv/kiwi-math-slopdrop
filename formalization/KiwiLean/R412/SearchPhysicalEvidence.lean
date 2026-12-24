import KiwiLean.R412.SearchPhysicalRails
import KiwiLean.R412.SearchLegTransport

/-! The row accepted by the common uniform preprocessing, not just some
geometry depending on an optimum, is the actual forest/atlas input up to
its explicitly recoverable pin, palette, and directed-end names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 55000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}

variable (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (htag : ∀ z,w.tag z=P.targetTag z)
  (hn : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)

private theorem active_ends {u : ℕ} (b : Shape u) (e : b.Cells) (c : b.Palette) :
    (b.pegTag (b.pieceSources e)=c ∨ b.pegTag (b.pieceTargets e)=c) ↔ b.active c e := by
  cases hb : b.leafTurn e <;> simp only [Shape.active,Shape.ruledFrom,Shape.ruledTo,hb,
    ite_true,ite_false,Bool.false_eq_true]
  tauto

include htag in
theorem support_exact (e : P.shape.Cells) :
    (w.scheme o).support e=(P.plot g xs o a).scheme.support e := by
  ext x
  exact (P.shape.maskFrom_iff w.tag e x).trans ((active_ends P.shape e (w.tag x)).trans
    ((P.active_at htag e x).trans P.run.oriented.support_iff.symm))

theorem graph_exact (hg : Represents g G) :
    (w.scheme o).graph=(P.plot g xs o a).scheme.graph := by
  apply SimpleGraph.ext
  funext x y
  exact propext (P.represents_augmented hg x y)

theorem aux_exact (x : P.shape.Points (X := X)) : (w.scheme o).aux x ↔ (P.plot g xs o a).scheme.aux x := by
  change _ ↔ P.run.oriented.auxiliary x
  rw [P.run.aux_iff]
  change Sum.elim (fun _ => False) (fun _ => True) x ↔ ∃ z : P.shape.Nodes,Sum.inr z=x
  cases x <;> simp

theorem forest_exact : (w.scheme o).trees=(P.plot g xs o a).scheme.trees := rfl

include htag in
theorem plan_exact : StarPlan.Related (w.scheme o).plan (P.plot g xs o a).scheme.plan
    P.colourEquiv P.rayEquiv := P.chart_plan w.tag htag (P.plot g xs o a).ready

#print axioms prepare_physical
#print axioms support_exact
#print axioms plan_exact
end KiwiLean.R412.Routing.Diagram.Search.Physical
