import KiwiLean.R412.SearchStaticFilledMatrix
/-! Raw contents and full preparation fee of the same stored LP words. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Stretch StaticMeter ForestMeter SparseMeter BitWork Spread
variable {h n D:ℕ} {b:Shape h} {g:Adj (Fin n)} {c:b.Clues (Fin n)} (w:b.PreparedRow g (List.finRange n) c D)
variable (q:w.NameCounts) (d:ℕ) (a:w.GroundCache q d) (cols:w.ShippedCols) (rows:w.ShippedRows)
    (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag))
attribute [local irreducible] Shape.rowSteps rowMark ShippedCols.address SparseMeter.rawRows SparseMeter.enteredRows writeAtSizes
def filledRaw :=
  let m:=a.points.1.length;let s:=baseSeeds h b.level.val m D p.labels.length
  rawRows p (cols.address w d) s.1.K s.1.den s.1.len (scaleRead (scaleBank (directions h) m).1) rows.seq.1
theorem fillWords_contents : (w.fillWords q d a cols rows p).1=(w.filledRaw q d a cols rows p).1 :=
  w.writeAtSizes_val q d a cols rows p _ _ _ _
theorem fillWords_priced (C:w.GroundCaps q d) (W:ℕ) (H:(w.filledRaw q d a cols rows p).2≤W) :
    (w.fillWords q d a cols rows p).2≤(1+a.edges.1.length*(d+d+d+4+4)+a.edges.1.length+3)+
      d+d+cols.seq.1.length+W*((3*a.edges.1.length+1)*(d+2)+d+4)+8 :=
  w.writeAtSizes_fee q d C a cols rows p _ _ _ _ W H
#print axioms fillWords_contents
#print axioms fillWords_priced
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
