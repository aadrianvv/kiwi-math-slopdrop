import KiwiLean.R412.SearchStaticRailRead
import KiwiLean.R412.SearchStaticPayloadBank
import KiwiLean.R412.SearchStaticNameCounts
import KiwiLean.R412.SearchStaticSourcedPorts
/-! All observations consumed by the LP evaluator, instantiated from one
actual accepted record in the all-candidate stream. The forest argument is
the literal emitted list of shape-tagged trees, never a metric oracle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 440000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
  (d:ℕ) (C:w.GroundCaps (readNameCounts rows o z w t base tag) d)
def actualDesk (hits:List (SerialHit h (Fin n))) : w.LPDesk×ℕ := by
  let b:=z.2.key;let q:=readNameCounts rows o z w t base tag
  let cache:=w.groundCache q d C
  let banks:=fromTreePayload rows o z hits (Executable.stock h).shape.length d
  let u:=distanceCash h b.level.val z.1.val;let v:=rangeCash h u
  let out:w.LPDesk:={
    edge:=hairProbe rows z.2.pegs o
    colour:=readTagAt b t base
    radial:=recomputeRadial rows o z t base
    mark:=recomputeMark rows o z w t base tag
    src:=banks.source
    trees:=banks.trees
    nodes:=Executable.rawNodes b
    edges:=b.standardWords.edges
    rawLabels:=cache.labels.1
    d:=u.1
    range:=v
    width:=d}
  exact (out,banks.fee+cache.labels.2+u.2+v.2+u.1*21+12)
theorem actualDesk_val (hits:List (SerialHit h (Fin n)))
    (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    (actualDesk rows o z w t base tag d C hits).1.Exact w o := by
  let b:=z.2.key;let v:=actualDesk rows o z w t base tag d C hits
  have B:=fromTreePayload_exact rows o z hits (Executable.stock h).shape.length d G g hg hn F
  let q:=readNameCounts rows o z w t base tag
  let cache:=w.groundCache q d C
  have L:cache.labels.1=w.labelList b.standardWords:=cache.label_eq.trans (List.nodup_dedup _).dedup
  exact ⟨fun x y=>congrFun (congrFun (hairProbe_actual b (clues o z.2) o rows z.2.pegs (fun _=>rfl)) x) y,
    tag,recomputeRadial_val rows o z w t base tag,recomputeMark_val rows o z w t base tag,
    B.1,B.2,L,Executable.rawNodes_complete b,b.standardWords_covers,
    distanceCash_val ..,rangeCash_val ..⟩
theorem physical_sparse_truth (hits:List (SerialHit h (Fin n)))
    (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    SparseMeter.Truth ((actualDesk rows o z w t base tag d C hits).1.ports w o) (w.write z.2.key.standardWords o) :=
  w.actual_sparse_ports _ o List.mem_finRange (actualDesk_val rows o z w t base tag d C hits G g hg hn F)
#print axioms actualDesk_val
#print axioms physical_sparse_truth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
