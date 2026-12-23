import KiwiLean.R412.SearchStaticSizedWriter
import KiwiLean.R412.SearchStaticNumericSeeds
/-! Bind the actual charged row writer to the original LP on a prepared
row without reducing the family of generated trees when checking numbers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 85000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch StaticMeter ForestMeter SparseMeter BitWork Spread
variable {h n D:ℕ} {b:Shape h} {g:Adj (Fin n)} {c:b.Clues (Fin n)} (w:b.PreparedRow g (List.finRange n) c D)
attribute [local irreducible] Shape.rowSteps rowMark ShippedCols.address SparseMeter.rawRows SparseMeter.enteredRows writeAtSizes
private theorem physicalCacheLength {q:w.NameCounts} {d:ℕ} (a:w.GroundCache q d) :
    a.points.1.length=count (b:=b) (X:=Fin n) := by
  rw [a.point_eq,(points_unique b _ (List.nodup_finRange n)).dedup]
  exact listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
private theorem boundWordSeeds (o:Fin n) (m l:ℕ) (M:m=count (b:=b) (X:=Fin n)) (L:l=(w.write b.standardWords o).labels.length) :
    let T:=w.write b.standardWords o
    let s:=baseSeeds h b.level.val m D l
    (value s.1.K:ℚ)=T.K ∧ value s.1.den=T.den ∧ value s.1.len=T.labels.length ∧
      ∀j,(value (scaleRead (scaleBank (directions h) m).1 j).1:ℚ)=T.scale j := by
  subst m;subst l;exact w.numeric_seed_reads b.standardWords o
def decodedWords (a:List RawLine) : List (ℚ×List ℚ):=a.map (fun v=>(v.rhs.read,v.cells.map Fraction.read))
def sourceSystemView (o:Fin n) : List (ℚ×List ℚ):=
  let o':=w.listing b.standardPrint List.mem_finRange
  let P:=(w.write b.standardWords o).compile o'.column.toEmbedding
  o'.visit.map (fun i=>(P.rhs i,(List.finRange w.numCols).map (fun j=>P.row i j)))
def fillWords (q:w.NameCounts) (d:ℕ) (a:w.GroundCache q d) (cols:w.ShippedCols) (rows:w.ShippedRows)
    (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag)) : List RawLine×ℕ :=
  let m:=a.points.1.length;let s:=baseSeeds h b.level.val m D p.labels.length
  w.writeAtSizes q d a cols rows p s.1.K s.1.den s.1.len (scaleRead (scaleBank (directions h) m).1)
theorem fillWords_read (o:Fin n) (q:w.NameCounts) (d:ℕ) (a:w.GroundCache q d) (cols:w.ShippedCols) (rows:w.ShippedRows)
    (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag))
    (truth:Truth p (w.write b.standardWords o)) :
    decodedWords (w.fillWords q d a cols rows p).1=w.sourceSystemView o := by
  let m:=a.points.1.length;let s:=baseSeeds h b.level.val m D p.labels.length
  let sread:=scaleRead (scaleBank (directions h) m).1
  let T:=w.write b.standardWords o
  let order:=w.listing b.standardPrint List.mem_finRange
  let view:=fun i=>( (T.compile order.column.toEmbedding).rhs i,
    (List.finRange w.numCols).map (fun j=>(T.compile order.column.toEmbedding).row i j))
  have S:=w.boundWordSeeds o m p.labels.length (w.physicalCacheLength a) (congrArg List.length truth.labels)
  have E:=rawRows_read p (cols.address w d) T truth order.column.toEmbedding (w.address_read cols d)
    s.1.K s.1.den s.1.len sread S.1 S.2.1 S.2.2.1 S.2.2.2 rows.seq.1
  exact (congrArg decodedWords (w.writeAtSizes_val q d a cols rows p s.1.K s.1.den s.1.len sread)).trans
    (E.trans (congrArg (List.map view) rows.eq_order))
#print axioms fillWords_read
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
