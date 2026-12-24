import KiwiLean.R412.SearchStaticGroundSchemas
import KiwiLean.R412.SearchMetadataAddresses
import KiwiLean.R412.SearchStaticSparsePorts

/-! ## SearchStaticPrintedCache -/
section
/-! Bind the metered type-directed expansion to the incumbent prepared row.
Ground LP names are not assumptions: vertices are emitted from the vertex
range and fixed nodes; labels from streamed pins times physical tree/point
ranges. All four ground alphabets have the original host order. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive StaticMeter ForestMeter
variable {h n D:ℕ} {b:Shape h} {g:Stretch.Cone.Run.Adj (Fin n)} {c:b.Clues (Fin n)}
  (w:b.PreparedRow g (List.finRange n) c D)
structure NameCounts where
  src : ℕ×ℕ
  srcHit : src.1=n
  trees : ℕ×ℕ
  treesHit : trees.1=count (b:=b) (X:=Fin n)^2
  sites : b.Cells→ℕ×ℕ
  sitesHit : ∀e,(sites e).1=b.rowSteps g c D w.tag e+1
  levels : ℕ×ℕ
  levelsHit : levels.1=levelCount (b:=b) (X:=Fin n)+1
structure GroundCaps (q:w.NameCounts) (d:ℕ) : Prop where
  src : n≤d ∧ q.src.2≤d
  tree : q.trees.1≤d ∧ q.trees.2≤d
  site : ∀e,(q.sites e).1≤d ∧ (q.sites e).2≤d
  level : q.levels.1≤d ∧ q.levels.2≤d
  nodes : (Executable.rawNodes b).length≤d
  edges : b.standardWords.edges.length≤d
  rays : b.standardPrint.rays.names.length≤d
private theorem inflate (d k:ℕ) (H:k≤40) : nameBound d k≤nameBound (nameBound d 40) 8 := by
  let v:=nameBound d 40
  have K:nameBound d k≤v:=Nat.pow_le_pow_right (by omega) H
  exact K.trans ((Nat.le_add_right v 16).trans (Nat.le_self_pow (by decide : (8:ℕ)≠0) (v+16)))
theorem name_center (d:ℕ) : d≤nameBound d 40 :=
  (Nat.le_add_right d 16).trans (Nat.le_self_pow (by decide : (40:ℕ)≠0) (d+16))
structure GroundCache (q:w.NameCounts) (d:ℕ) where
  points : NameList (b.Points (X:=Fin n))
  labels : NameList w.Label
  edges : NameList b.Cells
  rays : NameList b.RawRays
  point_eq : points.1=(b.points (List.finRange n)).dedup
  label_eq : labels.1=(w.labelList b.standardWords).dedup
  edge_eq : edges.1=b.standardWords.edges.dedup
  ray_eq : rays.1=b.standardPrint.rays.names
  point_size : nameLoad points≤nameBound (nameBound d 40) 8
  label_size : nameLoad labels≤nameBound (nameBound d 40) 8
  edge_size : nameLoad edges≤nameBound (nameBound d 40) 8
  ray_size : nameLoad rays≤nameBound (nameBound d 40) 8
def groundCache (q:w.NameCounts) (d:ℕ) (C:w.GroundCaps q d) : w.GroundCache q d := by
  let pts:=groundPoints b d q.src q.srcHit
  let labels:=labelNames w d q.sites q.sitesHit q.trees q.treesHit pts
  have P:pts.1=b.points (List.finRange n):=groundPoints_val ..
  have K:nameLoad pts≤nameBound d 12:=groundPoints_load b d q.src q.srcHit C.src.1 C.src.2 C.nodes
  refine ⟨pts,labels,readGround d b.standardWords.edges,readGround d b.standardPrint.rays.names,?_,?_,?_,readGround_eq ..,K.trans (inflate d 12 (by decide)),?_,?_,?_⟩
  · exact P.trans (points_unique b _ (List.nodup_finRange n)).dedup.symm
  · have L:=labelNames_val w d q.sites q.sitesHit q.trees q.treesHit pts P
    have N:(w.labelList b.standardWords).Nodup:=List.nodup_dedup _
    exact L.trans N.dedup.symm
  · exact (readGround_eq ..).trans (Finset.nodup_toList _).dedup.symm
  · exact (labelNames_load w d q.sites q.sitesHit q.trees q.treesHit pts C.edges C.site C.tree.1 C.tree.2 K).trans (inflate d 36 (by decide))
  · exact (readGround_bound d _ C.edges).trans (inflate d 4 (by decide))
  · exact (readGround_bound d _ C.rays).trans (inflate d 4 (by decide))
#print axioms groundCache

end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
end
