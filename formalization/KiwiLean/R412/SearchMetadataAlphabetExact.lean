import KiwiLean.R412.SearchMetadataAlphabet
import KiwiLean.R412.SearchMetadataColumnScan
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V E : Type} [Fintype X] [DecidableEq X] {H : Diagram V E} {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

def metadataColumnScan (k:w.Column) (t:ℕ) (as:List w.Column) : ℕ×ℕ :=
  RawMatrix.scanColumn (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X)) k t as

theorem metadataColumnScan_work (k:w.Column) (t:ℕ) (as:List w.Column) :
  (w.metadataColumnScan k t as).2≤1+as.length*(t+4) :=
  RawMatrix.scanColumn_bound (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X)) k t as

theorem metadataAlphabet_spec (p : b.HostPrint) (hx : ∀x,x∈xs) :
    (w.metadataAlphabet p hx).length=w.numCols ∧
    ∀ (k : w.Column) (t:ℕ),(w.metadataColumnScan k t (w.metadataAlphabet p hx)).1=((w.listing p hx).column k).val := by
  let points : Printed (b.Points (X:=X)) := Printed.cover (b.points xs) (b.points_complete hx)
  let names : Printed w.Label := Printed.cover (w.labelList p.word) (w.ordered_label_cover p hx)
  let cells : Printed b.Cells := Printed.cover p.word.edges p.everyEdge
  constructor
  · exact RawMatrix.physicalAlphabet_length (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X))
  · intro k t
    exact RawMatrix.scanColumn_number (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag) (levelCount (b:=b) (X:=X)) rfl k t


end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
