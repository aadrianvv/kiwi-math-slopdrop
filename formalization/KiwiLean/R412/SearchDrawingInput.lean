import KiwiLean.R412.SearchPreparedSockets
import KiwiLean.R412.SearchRecoveredTracks
import KiwiLean.R412.SearchRawTrial

/-! Common proof interface for a decoded row. Its arguments are the
source, the printed row and the host placement. The structure is not an
argument of the algorithm; its physical construction is the true-row lemma. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Stretch.Cone.Run
variable {X V₀ E₀ : Type} [Fintype X] [DecidableEq X] {H₀ : Diagram V₀ E₀}
  {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (o : X) [Nonempty (TreeId (b := b) (X := X))]

structure Drawing (G : SimpleGraph X) where
  houses : (w.scheme o).Catalogue
  panelsFinite : ∀ c, Fintype (houses.panel c).V
  panelCap : ∀ c,@Fintype.card (houses.panel c).V (panelsFinite c)≤Fintype.card b.Nodes
  pegs : houses.Junctions
  port : pegs.Ports
  tests : (w.scheme o).LocalTests
  tracks : (w.scheme o).Tracks
  pins : (w.scheme o).Pins
  collars : (w.scheme o).Collars
  outside : (w.scheme o).Exterior
  anchors : tracks.Anchors
  axes : houses.Axes
  stops : Scheme.Catalogue.Junctions.Stops axes (port.roads tracks tests)
  onPort : ∀ e x,b.portBit e x=true ↔ pegs.onPort e x
  isClosed : ∀ e,port.internal e=b.junctionBit (b.ruledTo e)
  forest : TreeList (w.scheme o).graph (w.scheme o).trees (w.scheme o).W
  augmented : Augmentation G (w.scheme o).graph
  includeVertex : augmented.inc=Sum.inl
  adjacent : ∀ x y,G.Adj x y → (w.scheme o).graph.Adj (augmented.inc x) (augmented.inc y)

namespace Drawing
variable {w o} {G : SimpleGraph X} (A : w.Drawing o G) (p : Placement H₀ b)

def wires := w.installedLinkage o p (A.port.roads A.tracks A.tests) A.onPort A.isClosed

theorem frozen_vertex : (A.wires p).sockets.vertex=p.onSource := rfl
theorem frozen_piece : (A.wires p).sockets.piece=p.install.edge := rfl
theorem frozen_flip : (A.wires p).flip=p.flip := rfl

end Drawing
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
