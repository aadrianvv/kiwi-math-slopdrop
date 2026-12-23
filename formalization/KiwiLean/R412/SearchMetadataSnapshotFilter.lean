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
theorem snapshot_guards [Nonempty z.2.key.Cells] (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    let C:=w.toCode p scr o List.mem_finRange
    ((flagRead (IMG).guards.allowed k (e,x)).1=true↔x∈C.scales.support e) ∧
    ((flagRead (IMG).guards.frozen k (e,x)).1=true↔x∈C.chart.forbidden e) ∧ (IMG).guards.aux.toFinset=C.aux := by
  let b:=z.2.key;let A:=(buildAxisRows rows o z t base k).1
  let f:=readTagAt b t base;let r:=savedRad A k
  let u:=distanceCash h b.level.val z.1.val
  have D:(unaryMul 20000 u.1).1=20000*Shape.PreparedRow.stepD (b:=b) (D:=z.1.val):=by
    rw [(unaryMul_val ..).1];exact congrArg (20000*·) (distanceCash_val ..)
  have C:(cached).points.1=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have O:∀a,a∈(cached).edges.1:=fun a=>(cached).edge_eq ▸ List.mem_dedup.mpr (b.standardWords_covers a)
  have R:∀l,l∈(cached).rays.1:=fun a=>(cached).ray_eq ▸ b.standardPrint.rays.full a
  let out:=(b.guardDesk (cached).edges.1 (cached).points.1 r f (cached).rays.1 (unaryMul 20000 u.1).1 k).1
  change ((flagRead out.allowed _ _).1=true↔_) ∧ ((flagRead out.frozen _ _).1=true↔_) ∧ out.aux.toFinset=_
  dsimp only [out];rw [D,C]
  exact w.guardDesk_actual (cached).edges.1 O p scr o List.mem_finRange r f (cached).rays.1 R k tag
    (savedRad_exact rows o z t base w tag k) e x
#print axioms snapshot_guards
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
