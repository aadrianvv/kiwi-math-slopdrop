import KiwiLean.R412.SectorWitness
import KiwiLean.R412.SearchPhysicalComparison
import KiwiLean.R412.SearchPhysicalNames
import KiwiLean.R412.SearchRecoveredStops
import KiwiLean.R412.SearchDrawingInput
import KiwiLean.R412.SearchPhysicalAxes
import KiwiLean.R412.SearchPhysicalPortsRead

/-! On the actual optimum row, instantiate every field of the decoded
drawing interface: the walks consist of the original physical graph
steps, while the port predicates and end flags are precisely the stored
Boolean tests on the selected shape. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 180000
open scoped Classical KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}
  (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (hg : Represents g G) (ht : ∀ z,w.tag z=P.targetTag z)
  (n : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)
  (hr : ∀ e,(w.scheme o).ruler e=Ruler.fromIndex (n e) ((P.plot g xs o a).scheme.ruler e))

private def graphInclusion : Augmentation G (Hair.graph G P.run.owner) where
  inc := Sum.inl
  back := Hair.back P.run.owner
  left _ := rfl
  step := by
    rintro (x|x) (y|y) h
    · exact .inr h
    · exact .inl h
    · exact .inl (Eq.symm (show y=P.run.owner x from h))
    contradiction

private def rebase {V X : Type} {G : SimpleGraph V} {H K : SimpleGraph X} (h : H=K)
    (a : Augmentation G K) : Augmentation G H := h.symm ▸ a

private theorem rebase_inc {V X : Type} {G : SimpleGraph V} {H K : SimpleGraph X} (h : H=K)
    (a : Augmentation G K) : (rebase h a).inc=a.inc := by subst K; rfl

include hg ht n hr in
def drawing_on_input (hx : ∀ x,x ∈ xs) :
    let _ : Nonempty (Fin (P.count^2)) := ⟨⟨0,by have := P.card_two; positivity⟩⟩
    w.Drawing o G := by
  intro hi
  let A := P.plot g xs o a
  let R := w.scheme o
  let cmp := P.readComparison w o a hg ht n hr
  let C := A.actualCatalogue
  let N := A.actualJunctions
  let Q := A.actualPorts
  let V := A.tracks
  have sites (e) (j) : ∃ k,(R.ruler e).site j=(A.scheme.ruler e).site k :=
    ⟨j.cast (congrArg (·+1) (n e)),cast_site (R.ruler e) (A.scheme.ruler e) (n e) (hr e) j⟩
  let src := rebase cmp.graph P.graphInclusion
  have plain : src.inc=Sum.inl := rebase_inc cmp.graph P.graphInclusion
  let nums (c : P.shape.Palette) : Fintype ((cmp.catalogue C).panel c).V :=
    Fintype.ofFinite (P.run.oriented.sectors.Nodes (P.colourEquiv.symm c))
  have cap (c) : @Fintype.card ((cmp.catalogue C).panel c).V (nums c)≤Fintype.card P.shape.Nodes := by
    let _ := nums c
    exact Fintype.card_le_of_injective (fun z : P.run.oriented.sectors.Nodes (P.colourEquiv.symm c) => z.val) Subtype.val_injective
  exact {
    houses := cmp.catalogue C
    panelsFinite := nums
    panelCap := cap
    pegs := cmp.junctions N
    port := cmp.ports N Q
    tests := cmp.pull A.tests
    tracks := cmp.tracks V
    pins := cmp.pins A.pins
    collars := cmp.collars A.collars
    outside := cmp.exterior A.exterior
    anchors := cmp.anchors V A.anchors (Equiv.refl _) (fun _ => rfl) sites
    axes := cmp.axes A.actualAxes
    stops := cmp.stops Q V A.tests A.actualAxes A.actualStops
    onPort := fun e x => (P.port_read g xs o a e x).trans (cmp.onPort N e x).symm
    isClosed := fun e => (P.close_read g xs o a e).symm
    forest := by
      change TreeList R.graph R.trees _
      rw [cmp.graph,P.forest_exact w o a]
      exact (P.forest_valid hg hx o a).1
    augmented := src
    includeVertex := plain
    adjacent := fun x y h => by rw [plain,cmp.graph]; exact Hair.old G P.run.owner h }

#print axioms drawing_on_input
end KiwiLean.R412.Routing.Diagram.Search.Physical
