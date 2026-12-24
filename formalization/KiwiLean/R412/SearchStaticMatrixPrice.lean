import KiwiLean.R412.SearchStaticMatrixRecord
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
/-- The conservative serial machine computes one physical copy of the
observation data for the writer and one for the fee registers. Pay both. -/
def billPayload {A:Type} (v:A×ℕ) (prep:ℕ) : A×ℕ := (v.1,2*prep+v.2+16)
theorem billPayload_head {A:Type} (v:A×ℕ) (prep:ℕ) : (billPayload v prep).1=v.1 := rfl
def prepOnRecord (hits:List (SerialHit h (Fin n))) : ℕ :=
  let b:=z.2.key;let q:=readNameCounts rows o z w t base tag
  let cache:=w.groundCache q d C;let col:=w.produceColumns q d C cache;let visit:=w.produceRows q d C cache col
  let v:=actualDesk rows o z w t base tag d C hits;let p:=v.1.ports w o
  let m:=cache.points.1.length
  let seeds:=baseSeeds h b.level.val m z.1.val p.labels.length
  let s:=scaleBank (directions h) m
  cache.points.2+cache.edges.2+cache.rays.2+cache.labels.2+col.seq.2+visit.seq.2+v.2+
    (v.1.kept w).2+m+p.labels.length+seeds.2+s.2
def acceptedLP (hits:List (SerialHit h (Fin n))) : List RawLine×ℕ :=
  billPayload (matrixOnRecord rows o z w t base tag d C hits) (prepOnRecord rows o z w t base tag d C hits)
#print axioms acceptedLP
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
