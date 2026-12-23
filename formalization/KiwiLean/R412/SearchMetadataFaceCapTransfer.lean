import KiwiLean.R412.SearchMetadataFacePort
import KiwiLean.R412.SearchTapeFaceInterface
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
theorem faceAt_caps {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r) (y:TapeRow m) (w t:ℕ) (pos:1≤w)
    (col:1+s.col.length*(s.width+4)+3≤t)
    (site:∀e(i:Fin (r e+1)),(savedSite s.axes (.inl o) s.width e i.val).2≤t)
    (root:∀e,(b.endpoint s.rulers o s.width false e).2≤t)
    (norm:(copyScalar s.norm).1.width≤w ∧ (copyScalar s.norm).2≤t)
    (mass:(copyScalar s.density).1.width≤w ∧ (copyScalar s.density).2≤t)
    (mark:∀e i x,(s.edgeMember K e i x).2≤t)
    (scale:∀j:Fin (N+1),(clockScale s.scaleBank j.val).1.width≤w ∧ (clockScale s.scaleBank j.val).2≤t)
    (bd:(copyScalar s.bRat).1.width≤w ∧ (copyScalar s.bRat).2≤t)
    (base:(copyScalar s.K).1.width≤w ∧ (copyScalar s.K).2≤t) (vec:∀i,(y.fetch i).1.width≤w):
    (s.faceAt K o depth wide ranks).RawCaps y w t:=by
  refine ⟨pos,?_,fun _ e i=>site e i,fun _ e=>root e,fun _ _=>norm,fun _ _ _=>mass,
    fun e i _ x=>mark e i x,scale,bd,base,vec⟩
  intro j e u
  exact (s.keyed_fee K _).trans col
#print axioms faceAt_caps
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
