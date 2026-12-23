import KiwiLean.R412.SearchTapeReportUnit
import KiwiLean.R412.SearchMetadataFacePort
import KiwiLean.R412.SearchMetadataPageDims
import KiwiLean.R412.SearchMetadataClockPort
import KiwiLean.R412.SearchTapeActualBook

/-! Graph-free signed sheet and its exact original finite-type casts, without the adaptive solver. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Bump.Exact Adaptive
namespace Snapshot
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
def reportAt {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (book:FinBook b.Cells) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r):ReportDevice (b.Points (X:=Fin n)) I b.Cells b.RawRays N m r where
  face:=s.faceAt K o depth wide ranks
  table:=b.boardDeckRead s.board s.width
  xs:=s.points
  es:=book.data
  eq:=s.pointWire K
  edge:=book.sameKey s.width
  rank:=savedCount s.axes s.width
  raw:=savedFraction s.axes s.width
  right:=savedRight s.axes (.inl o) s.width
  D:=copyScalar s.D
  delta:=copyScalar s.delta
  key:=s.width
def cellReport (K:s.Keys) (o:Fin n) (book:FinBook b.Cells):=
  s.reportAt K o book (rfl:s.degreeMax=s.degreeMax) (rfl:s.col.length=s.col.length) (rfl:s.rank=s.rank)
omit [Fintype V] [Fintype E] in
theorem reportAt_public {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (book:FinBook b.Cells) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r):HEq (s.reportAt K o book depth wide ranks) (s.cellReport K o book):=by
  subst N;subst m;subst r;rfl
end Snapshot
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
noncomputable def publishedReport :=
  let Z:=a.pageDims p scr;(S).reportAt K a.o ((S).ordinals K).1.es Z.1 Z.2.1 Z.2.2
theorem publishedReport_public: HEq (a.publishedReport p scr) ((S).cellReport K a.o ((S).ordinals K).1.es):=
  (S).reportAt_public K a.o _ _ _ _
#print axioms publishedReport_public
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
