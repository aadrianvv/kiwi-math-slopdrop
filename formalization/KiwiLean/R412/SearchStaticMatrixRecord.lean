import KiwiLean.R412.SearchStaticFilledMatrix
import KiwiLean.R412.SearchStaticAcceptedDesk
import KiwiLean.R412.SearchStaticSizedWriter
import KiwiLean.R412.SearchStaticNumericSeeds
import KiwiLean.R412.SearchStaticSparseKernel
/-! The accepted record's entire immutable LP table, written on the
physical signed-rational wire. The sparse matrix, column addresses, visit
order and every source-dependent number are outputs, not hypotheses. -/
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
def matrixOnRecord (hits:List (SerialHit h (Fin n))) : List RawLine×ℕ :=
  let q:=readNameCounts rows o z w t base tag;let a:=w.groundCache q d C
  let cols:=w.produceColumns q d C a;let visit:=w.produceRows q d C a cols
  let v:=actualDesk rows o z w t base tag d C hits;let p:=v.1.ports w o
  w.fillWords q d a cols visit p
#print axioms matrixOnRecord
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
