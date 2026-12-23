import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchMetadataPhysicalRails
import KiwiLean.R412.SearchMetadataClockAddresses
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
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
local notation "q" => readNameCounts rows o z w t base tag
local notation "cached" => w.groundCache q k cap
theorem snapshot_board [Nonempty z.2.key.Cells] :
    let b:=z.2.key;let C:=w.toCode p scr o List.mem_finRange
    Models C.scales.board (b.boardDeckRead IMG.board k) ∧
      Fits (b.boardDeckRead IMG.board k) (Shape.boardShelf h) ((3*IMG.points.length^2+1)*(2*k+3)+4) := by
  let b:=z.2.key;let A:=(buildAxisRows rows o z t base k).1
  let f:=readTagAt b t base;let r:=savedRad A k
  let d:=distanceCash h b.level.val z.1.val
  have K:(unaryMul 20000 d.1).1=20000*Shape.PreparedRow.stepD (b:=b) (D:=z.1.val):=by
    rw [(unaryMul_val ..).1];exact congrArg (20000*·) (distanceCash_val ..)
  have J:IMG.points=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have C:cached.points.1=b.points (List.finRange n):=J
  have eq:b.boardDeckRead IMG.board k=
      Shape.PreparedRow.actualBoardReader (b:=b) (D:=z.1.val) (xs:=List.finRange n) o f r k := by
    change b.boardDeckRead (b.boardDeck o b.boardBook f r (unaryMul 20000 d.1).1 k cached.points.1).1 k=_
    rw [K,C];rfl
  rw [eq,J]
  exact ⟨w.boardReader_models o f r k tag (savedRad_exact rows o z t base w tag k) List.mem_finRange,
    Shape.PreparedRow.boardReader_fits (D:=z.1.val) o f r k List.mem_finRange⟩
theorem snapshot_guards [Nonempty z.2.key.Cells] (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    let C:=w.toCode p scr o List.mem_finRange
    ((flagRead IMG.guards.allowed k (e,x)).1=true↔x∈C.scales.support e) ∧
    ((flagRead IMG.guards.frozen k (e,x)).1=true↔x∈C.chart.forbidden e) ∧ IMG.guards.aux.toFinset=C.aux := by
  let b:=z.2.key;let A:=(buildAxisRows rows o z t base k).1
  let f:=readTagAt b t base;let r:=savedRad A k
  let u:=distanceCash h b.level.val z.1.val
  have D:(unaryMul 20000 u.1).1=20000*Shape.PreparedRow.stepD (b:=b) (D:=z.1.val):=by
    rw [(unaryMul_val ..).1];exact congrArg (20000*·) (distanceCash_val ..)
  have C:cached.points.1=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have O:∀a,a∈cached.edges.1:=fun a=>cached.edge_eq ▸ List.mem_dedup.mpr (b.standardWords_covers a)
  have R:∀l,l∈cached.rays.1:=fun a=>cached.ray_eq ▸ b.standardPrint.rays.full a
  let out:=(b.guardDesk cached.edges.1 cached.points.1 r f cached.rays.1 (unaryMul 20000 u.1).1 k).1
  change ((flagRead out.allowed _ _).1=true↔_) ∧ ((flagRead out.frozen _ _).1=true↔_) ∧ out.aux.toFinset=_
  dsimp only [out];rw [D,C]
  exact w.guardDesk_actual cached.edges.1 O p scr o List.mem_finRange r f cached.rays.1 R k tag
    (savedRad_exact rows o z t base w tag k) e x
theorem snapshot_rail [Nonempty z.2.key.Cells] (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n))
    (j:Fin (z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e+1)):
    let C:=w.toCode p scr o List.mem_finRange
    (savedFraction IMG.axes k e x).1.read=C.chart.raw e x ∧
    (savedCount IMG.axes k e).1=C.n e ∧
    (savedSite IMG.axes (.inl o) k e j.val).1=C.scales.site e j ∧
    (savedRight IMG.axes (.inl o) k e).1=C.scales.right e ∧
    (z.2.key.endpoint IMG.rulers o k false e).1=C.scales.left e := by
  exact ⟨savedFraction_exact rows o z t base w tag k e x,savedCount_exact rows o z t base w tag k e,
    savedSite_exact rows o z t base w tag k ⟨e,j⟩,savedRight_exact rows o z t base w tag k e,
    (z.2.key.endpoint_reads o k e).1⟩
#print axioms snapshot_board
#print axioms snapshot_guards
#print axioms snapshot_rail
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
