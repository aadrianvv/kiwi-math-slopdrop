import KiwiLean.R412.SearchMetadataNamedKeys
import KiwiLean.R412.SearchMetadataAnchorShape
import KiwiLean.R412.SearchMetadataSnapshotValues
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type}
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
set_option quotPrecheck false
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
theorem sem_anchor (i:w.Label) :
    let K:=snapshot_keys rows o z w t base tag k cap p scr hits
    ((IMG).keyAnchor K i).1=i.2.2 := by
  let b:=z.2.key
  have P:(IMG).rank=b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag:=
    funext (savedCount_exact rows o z t base w tag k)
  have R:(IMG).points.length=Shape.PreparedRow.count (b:=b) (X:=Fin n):=by
    rw [(snapshot_columns rows o z w t base tag k cap p scr hits).1]
    exact listing_size _ (b.points_complete List.mem_finRange) (points_unique _ _ (List.nodup_finRange n))
  exact Snapshot.anchor_for_shape (b.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag)
    (Shape.PreparedRow.count (b:=b) (X:=Fin n)) IMG (snapshot_keys rows o z w t base tag k cap p scr hits) P R i
#print axioms sem_anchor
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
