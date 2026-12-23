import KiwiLean.R412.SearchMetadataColumnNames
import KiwiLean.R412.SearchPrintedLP
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

def metadataAlphabet (p : b.HostPrint) (hx : ∀ x,x∈xs) : List w.Column := by
  letI : Printed (b.Points (X:=X)) := Printed.cover (b.points xs) (b.points_complete hx)
  letI : Printed w.Label := Printed.cover (w.labelList p.word) (w.ordered_label_cover p hx)
  letI : Printed b.Cells := Printed.cover p.word.edges p.everyEdge
  exact RawMatrix.physicalAlphabet (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X))


end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
