import KiwiLean.R412.SearchMetadataClockPort
import KiwiLean.R412.SearchMetadataClockBoardRead
import KiwiLean.R412.SearchMetadataPublicClock
import KiwiLean.R412.SearchTapePageGame
/-! Bind the graph-free, physical clock cart to the entire original kit
on every parsed candidate LP point. No validity of a guessed drawing,
oracle for profile/mask, feasible program, or successful sample is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact BoardMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
def publishedCart (M:ℕ):=
  let F:=a.pageDims p scr;(S).cartAt K a.o M F.1 F.2.1 F.2.2
theorem publishedCart_public (M:ℕ): HEq (a.publishedCart p scr M) ((S).cellCart K a.o M):=
  (S).cartAt_public K a.o M _ _ _
variable [Nonempty a.z.2.key.Cells]
local notation "T" => (a.w.toCode p scr a.o List.mem_finRange).scales
theorem publishedCart_rows (M:ℕ) (y:TapeRow a.w.numCols) (ok:y.ok) :
    (a.publishedCart p scr M).Reads y ((T).kit M y.point) := by
  let f:=a.publishedFace p scr
  let g:=a.z.2.key.boardDeckRead (S).board (S).width
  have B:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have G:=a.publishedFace_reads p scr y
  have L:=a.labelCells_for_buckets p scr
  have X:=(snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits).1
  have R (j:ℕ) (x z:a.z.2.key.Points (X:=Fin a.n)):=liveBoard_reads T g (S).points (K).points.2
    B.1 _ _ B.2 f (savedCount (S).axes (S).width) M y ok G j x z
  refine ⟨rfl,X,(K).points.2,(K).points.1,fun x z=>((S).pointWire_spec K x z).1,L.2.1,L.1,?_,?_,G.bound,G.base,?_,?_,?_,?_,?_⟩
  · intro i _;exact ⟨L.2.2.2.2.1,L.2.2.2.1 i⟩
  · intro i _ x;change ((S).globalMember K i x).1=true↔_
    rw [(S).globalMember_spec];exact L.2.2.1 i x
  · intro j hj;exact G.scale ⟨j,Nat.lt_succ_of_le hj⟩
  · intro j _ x z;exact Fin.ext (a.published_clock p scr j 0 x x z).1
  · intro j _ i _ u x z;exact Fin.ext (a.published_clock p scr j i u x z).2
  · intro j _ x z;exact (R j x z).1
  · intro j _ x;exact (R j x x).2
theorem publishedCart_topology (M:ℕ): (a.publishedCart p scr M).Topology T M :=
  ⟨a.publishedCart_rows p scr M,(snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits).1⟩
#print axioms publishedCart_public
#print axioms publishedCart_rows
#print axioms publishedCart_topology
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
