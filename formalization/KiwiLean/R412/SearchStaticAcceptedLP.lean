import KiwiLean.R412.SearchStaticAcceptedPrinter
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
attribute [local irreducible] Shape.PreparedRow.fillWords Shape.PreparedRow.sourceSystemView Shape.PreparedRow.decodedWords
private theorem inputMatrix_read (hits:List (SerialHit h (Fin n)))
    (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    Shape.PreparedRow.decodedWords (matrixOnRecord rows o z w t base tag d C hits).1=w.sourceSystemView o := by
  let q:=readNameCounts rows o z w t base tag;let a:=w.groundCache q d C
  let cols:=w.produceColumns q d C a;let visit:=w.produceRows q d C a cols
  let v:=actualDesk rows o z w t base tag d C hits;let p:=v.1.ports w o
  change Shape.PreparedRow.decodedWords (w.fillWords q d a cols visit p).1=w.sourceSystemView o
  exact w.fillWords_read o q d a cols visit p (physical_sparse_truth rows o z w t base tag d C hits G g hg hn F)
attribute [local irreducible] matrixOnRecord acceptedLP
theorem acceptedLP_actual (hits:List (SerialHit h (Fin n)))
    (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    Shape.PreparedRow.decodedWords (acceptedLP rows o z w t base tag d C hits).1=w.sourceSystemView o :=
  (congrArg Shape.PreparedRow.decodedWords (matrixFirst rows o z w t base tag d C hits)).trans
    (inputMatrix_read rows o z w t base tag d C hits G g hg hn F)
#print axioms acceptedLP_actual
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
