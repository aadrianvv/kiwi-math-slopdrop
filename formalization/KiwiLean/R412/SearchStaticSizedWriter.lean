import KiwiLean.R412.SearchStaticEnteredRows
import KiwiLean.R412.SearchStaticColumnVisitCore
/-! Dense column bounds, ruler-site cardinalities and scale levels are
read off the concrete generated tapes before running the numerical writer. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter ForestMeter SparseMeter BitWork
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
attribute [local irreducible] Shape.rowSteps rowMark ShippedCols.address SparseMeter.rawRows SparseMeter.enteredRows
private theorem enteredEdges (q:w.NameCounts) (d:ℕ) (cache:w.GroundCache q d) (e:b.Cells) : e∈cache.edges.1 := by
  rw [cache.edge_eq];exact List.mem_dedup.mpr (b.standardWords_covers e)
def writeAtSizes (q:w.NameCounts) (d:ℕ) (cache:w.GroundCache q d) (col:w.ShippedCols)
    (visit:w.ShippedRows) (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag))
    (K den len:Word) (scale:ℕ→Word×ℕ) : List RawLine×ℕ :=
  enteredRows d cache.edges.1 q.sites (w.enteredEdges q d cache) q.sitesHit q.levels q.levelsHit col.seq.1.length col.sized p (col.address w d) K den len scale visit.seq.1
theorem writeAtSizes_val (q:w.NameCounts) (d:ℕ) (cache:w.GroundCache q d) (col:w.ShippedCols)
    (visit:w.ShippedRows) (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag))
    (K den len:Word) (scale:ℕ→Word×ℕ) :
    (w.writeAtSizes q d cache col visit p K den len scale).1=(rawRows p (col.address w d) K den len scale visit.seq.1).1 :=
  enteredRows_val d cache.edges.1 q.sites (w.enteredEdges q d cache) q.sitesHit q.levels q.levelsHit col.seq.1.length col.sized p (col.address w d) K den len scale visit.seq.1
theorem writeAtSizes_fee (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) (cache:w.GroundCache q d) (col:w.ShippedCols)
    (visit:w.ShippedRows) (p:Ports (b.Points (X:=Fin n)) w.Label b.Cells b.RawRays (b.rowSteps g c D w.tag))
    (K den len:Word) (scale:ℕ→Word×ℕ) (W:ℕ) (E:(rawRows p (col.address w d) K den len scale visit.seq.1).2≤W) :
    (w.writeAtSizes q d cache col visit p K den len scale).2≤
      (1+cache.edges.1.length*(d+d+d+4+4)+cache.edges.1.length+3)+d+d+col.seq.1.length+
        W*((3*cache.edges.1.length+1)*(d+2)+d+4)+8 :=
  enteredRows_fee d cache.edges.1 q.sites (w.enteredEdges q d cache) q.sitesHit q.levels q.levelsHit col.seq.1.length col.sized p (col.address w d) K den len scale visit.seq.1 C.site C.level W E
#print axioms writeAtSizes_val
#print axioms writeAtSizes_fee
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
