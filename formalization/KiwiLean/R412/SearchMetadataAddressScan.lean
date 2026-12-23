import KiwiLean.R412.SearchMetadataAlphabetExact
import KiwiLean.R412.SearchMetadataAddressFinite
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

/-- Need no proof that an opaque query is already in bounds; all queries are
physical names in the alphabet. The proof field converts the integer found
by the scan to a finite address; it performs no runtime search. -/
def metadataAddress (p : b.HostPrint) (hx : ∀x,x∈xs) (t : ℕ) (k : w.Column) : Fin w.numCols×ℕ :=
  by
  letI : Printed (b.Points (X:=X)) := Printed.cover (b.points xs) (b.points_complete hx)
  letI : Printed w.Label := Printed.cover (w.labelList p.word) (w.ordered_label_cover p hx)
  letI : Printed b.Cells := Printed.cover p.word.edges p.everyEdge
  exact RawMatrix.finiteColumn (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X)) rfl k t

theorem metadataAddress_spec (p : b.HostPrint) (hx : ∀x,x∈xs) (t : ℕ) (k : w.Column) :
    (w.metadataAddress p hx t k).1=(w.listing p hx).column k ∧
    (w.metadataAddress p hx t k).2≤1+w.numCols*(t+4)+3 := by
  let points : Printed (b.Points (X:=X)) := Printed.cover (b.points xs) (b.points_complete hx)
  let names : Printed w.Label := Printed.cover (w.labelList p.word) (w.ordered_label_cover p hx)
  let cells : Printed b.Cells := Printed.cover p.word.edges p.everyEdge
  exact RawMatrix.finiteColumn_spec (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X)) rfl k t
#print axioms metadataAddress_spec


end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
