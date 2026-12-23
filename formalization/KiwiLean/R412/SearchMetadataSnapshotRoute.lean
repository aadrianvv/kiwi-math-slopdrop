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
theorem snapshot_board [Nonempty z.2.key.Cells] :
    let b:=z.2.key;let C:=w.toCode p scr o List.mem_finRange
    Models C.scales.board (b.boardDeckRead (IMG).board k) ∧
      Fits (b.boardDeckRead (IMG).board k) (Shape.boardShelf h) ((3*(IMG).points.length^2+1)*(2*k+3)+4) := by
  let b:=z.2.key;let A:=(buildAxisRows rows o z t base k).1
  let f:=readTagAt b t base;let r:=savedRad A k
  let d:=distanceCash h b.level.val z.1.val
  have K:(unaryMul 20000 d.1).1=20000*Shape.PreparedRow.stepD (b:=b) (D:=z.1.val):=by
    rw [(unaryMul_val ..).1];exact congrArg (20000*·) (distanceCash_val ..)
  have J:(IMG).points=b.points (List.finRange n):=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have C:(cached).points.1=b.points (List.finRange n):=J
  have eq:b.boardDeckRead (IMG).board k=
      Shape.PreparedRow.actualBoardReader (b:=b) (D:=z.1.val) (xs:=List.finRange n) o f r k := by
    change b.boardDeckRead (b.boardDeck o b.boardBook f r (unaryMul 20000 d.1).1 k (cached).points.1).1 k=_
    rw [K,C];rfl
  change Models (w.rawBoard b.standardWords (Route.candidates b.RawRays)) (b.boardDeckRead (IMG).board k) ∧
    Fits (b.boardDeckRead (IMG).board k) (Shape.boardShelf h) ((3*(IMG).points.length^2+1)*(2*k+3)+4)
  rw [eq,J]
  exact ⟨w.boardReader_models o f r k tag (savedRad_exact rows o z t base w tag k) List.mem_finRange,
    Shape.PreparedRow.boardReader_fits (D:=z.1.val) o f r k List.mem_finRange⟩
#print axioms snapshot_board
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
