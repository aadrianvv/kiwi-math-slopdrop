import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchMetadataPhysicalRails
/-! Bind the actual immutable image to all later callbacks, without
rebuilding any list per query. All properties continue to hold for a
geometrically bad but syntactically accepted row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter BitWork BoardMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
set_option quotPrecheck false
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
local notation "q" => readNameCounts rows o z w t base tag
local notation "cached" => w.groundCache q k cap
theorem snapshot_rail [Nonempty z.2.key.Cells] (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n))
    (j:Fin (z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e+1)):
    let C:=w.toCode p scr o List.mem_finRange
    (savedFraction (IMG).axes k e x).1.read=C.chart.raw e x ∧
    (savedCount (IMG).axes k e).1=C.n e ∧
    (savedSite (IMG).axes (.inl o) k e j.val).1=C.scales.site e j ∧
    (savedRight (IMG).axes (.inl o) k e).1=C.scales.right e ∧
    (z.2.key.endpoint (IMG).rulers o k false e).1=C.scales.left e := by
  exact ⟨savedFraction_exact rows o z t base w tag k e x,savedCount_exact rows o z t base w tag k e,
    savedSite_exact rows o z t base w tag k ⟨e,j⟩,savedRight_exact rows o z t base w tag k e,
    (z.2.key.endpoint_reads o k e).1⟩
#print axioms snapshot_rail
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
