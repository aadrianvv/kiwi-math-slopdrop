import KiwiLean.R412.SearchTapeReportPorts

/-! Binding the stored report arrays to a numerical model at already
specified finite column and rail ranks. This lemma is independent of
the particular prepared row or winning guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 240000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open BitWork Bump Bump.Exact Perturbation.Exact Adaptive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C A:Type} (s:Snapshot b I C p scr n)
set_option quotPrecheck false
local notation "X" => b.Points (X:=Fin n)
set_option linter.unusedSectionVars false in
theorem reportAt_models {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (book:FinBook b.Cells)
    (depth:s.degreeMax=N) (wide:s.col.length=m) (ranks:s.rank=r)
    (T:Tables X I b.RawRays b.Cells N m r) (Z:Menu X I b.Cells A)
    (face:∀y:TapeRow m,y.ok→(s.faceAt K o depth wide ranks).Reads T y)
    (board:BoardMeter.Models T.board (b.boardDeckRead s.board s.width)) (verts:s.points=T.vertices)
    (d:GoodRead (copyScalar s.D) Z.D) (del:GoodRead (copyScalar s.delta) Z.Δ)
    (raw:∀e x,GoodRead (savedFraction s.axes s.width e x) (Z.raw e x))
    (right:∀e,(savedRight s.axes (.inl o) s.width e).1=T.right e):
    (s.reportAt K o book depth wide ranks).Models T Z:=by
  exact ⟨face,board,verts,K.points.2,book.total,fun x z=>(s.pointWire_spec K x z).1,
    fun e f=>(book.sameKey_spec s.width e f).1,d,del,raw,right⟩
#print axioms reportAt_models
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
