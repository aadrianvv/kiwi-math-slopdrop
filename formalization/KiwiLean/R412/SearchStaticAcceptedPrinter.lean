import KiwiLean.R412.SearchStaticMatrixRecord
import KiwiLean.R412.SearchStaticMatrixPrice
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
attribute [local irreducible] Shape.rowSteps Shape.PreparedRow.rowMark Shape.PreparedRow.groundCache Shape.PreparedRow.produceColumns Shape.PreparedRow.produceRows Shape.PreparedRow.ShippedCols.address SparseMeter.rawRows Shape.PreparedRow.writeAtSizes actualDesk
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
  (d:ℕ) (C:w.GroundCaps (readNameCounts rows o z w t base tag) d)
attribute [local irreducible] billPayload matrixOnRecord prepOnRecord
theorem matrixFirst (hits:List (SerialHit h (Fin n))) :
    (acceptedLP rows o z w t base tag d C hits).1=(matrixOnRecord rows o z w t base tag d C hits).1 :=
  billPayload_head (matrixOnRecord rows o z w t base tag d C hits) (prepOnRecord rows o z w t base tag d C hits)
#print axioms matrixFirst
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
