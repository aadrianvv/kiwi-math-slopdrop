import KiwiLean.R412.SearchMetadataImageKeys
import KiwiLean.R412.SearchMetadataAlphabetExact
set_option autoImplicit false
set_option synthInstance.maxSize 6144
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X} {xs:List X} {c:b.Clues X}
    (w:b.PreparedRow g xs c D)
theorem columnScan_other (d:DecidableEq w.Column) (j:w.Column) (k:ℕ) (l:List w.Column):
    (@scanIdx _ d j k l).1=(w.metadataColumnScan j k l).1 := by
  unfold metadataColumnScan RawMatrix.scanColumn
  apply congrArg (fun u:DecidableEq w.Column=>(@scanIdx _ u j k l).1)
  exact Subsingleton.elim _ _
#print axioms columnScan_other
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
