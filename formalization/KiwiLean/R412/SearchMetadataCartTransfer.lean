import KiwiLean.R412.SearchMetadataClockPort
import KiwiLean.R412.SearchMetadataClockBoardRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork BoardMeter Bump Bump.Exact
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} [DecidableEq I] (s:Snapshot b I C p scr n)
set_option quotPrecheck false
local notation "X" => b.Points (X:=Fin n)
theorem cartAt_reads {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (M:ℕ) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r) (y:TapeRow m) (ok:y.ok) (T:Tables X I b.RawRays b.Cells N m r)
    (G:(s.faceAt K o depth wide ranks).Reads T y) (verts:s.points=T.vertices)
    (labels:∀i,i∈s.labels.active↔i∈T.labels.labels) (names:s.labels.active.Nodup)
    (mass:∀i,GoodRead (copyScalar s.density) (T.labels.mass i))
    (points:∀i x,(flagRead s.labels.point s.width (i,x)).1=true↔x∈T.labels.points i)
    (clk:∀j i u x z, (s.keyedBase K j x z).1.val=(T.coor.base j x z).val ∧
      (s.keyedExtra K j i u x z).1.val=(T.coor.extra j i u x z).val)
    (u v:ℕ) (model:Models T.board (b.boardDeckRead s.board s.width))
    (fits:Fits (b.boardDeckRead s.board s.width) u v):
    (s.cartAt K o M depth wide ranks).Reads y (T.kit M y.point):=by
  let f:=s.faceAt K o depth wide ranks;let get:=b.boardDeckRead s.board s.width
  have B (j:ℕ) (x z:X):=liveBoard_reads T get s.points K.points.2 model u v fits f
    (savedCount s.axes s.width) M y ok G j x z
  refine ⟨rfl,verts,K.points.2,K.points.1,fun x z=>(s.pointWire_spec K x z).1,labels,names,
    fun i _=>mass i,?_,G.bound,G.base,fun j hj=>G.scale ⟨j,Nat.lt_succ_of_le hj⟩,
    fun j _ x z=>Fin.ext (clk j 0 x x z).1,fun j _ i _ u x z=>Fin.ext (clk j i u x z).2,
    fun j _ x z=>(B j x z).1,fun j _ x=>(B j x x).2⟩
  intro i _ x
  change (s.globalMember K i x).1=true↔x∈T.labels.points i
  rw [s.globalMember_spec]
  exact points i x
#print axioms cartAt_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
