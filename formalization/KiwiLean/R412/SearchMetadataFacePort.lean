import KiwiLean.R412.SearchMetadataImageKeys
import KiwiLean.R412.SearchTapeStripProject
/-! Runtime rail/label page over the publicly decoded alphabet. Every
field of FacePage is a stored array reader. The alternative dependent
indices in faceAt are proof-erased casts for confirming semantics. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
def copyScalar (q:Fraction):QRead:=(q,q.width+3)
def edgeMember (K:s.Keys) (e:b.Cells) (i:I) (x:b.Points (X:=Fin n)):Bool×ℕ := by
  letI:=s.keyLabelEq K
  let u:=flagRead s.labels.point s.width (i,x)
  let v:=flagRead s.guards.allowed s.width (e,x)
  exact (u.1&&v.1,u.2+v.2+3)
theorem edgeMember_eq [DecidableEq I] (K:s.Keys) (e:b.Cells) (i:I) (x:b.Points (X:=Fin n)):
    (s.edgeMember K e i x).1=((flagRead s.labels.point s.width (i,x)).1 && (flagRead s.guards.allowed s.width (e,x)).1) := by
  unfold edgeMember
  rw [show s.keyLabelEq K=‹DecidableEq I› from Subsingleton.elim ..]
theorem edgeMember_work (K:s.Keys) (e:b.Cells) (i:I) (x:b.Points (X:=Fin n)):
    (s.edgeMember K e i x).2≤((3*s.labels.point.length+1)*(s.width+1)+3)+
      ((3*s.guards.allowed.length+1)*(s.width+1)+3)+3:=by
  let _ :=s.keyLabelEq K
  exact Nat.add_le_add_right (Nat.add_le_add (flagRead_fee s.labels.point s.width (i,x))
    (flagRead_fee s.guards.allowed s.width (e,x))) 3
def faceAt {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r) : FacePage (b.Points (X:=Fin n)) I b.Cells N m r where
  face j e:=
    { col:=fun q=>
        let a:=s.keyedStrip K (j.cast (congrArg (·+1) depth.symm)) e
          (cast (congrArg (RulerIndex (b.Points (X:=Fin n)) I) (congrFun ranks e).symm) q)
        (a.1.cast wide,a.2)
      site:=fun i=>savedSite s.axes (.inl o) s.width e i.val
      root:=b.endpoint s.rulers o s.width false e
      norm:=copyScalar s.norm }
  weights:=fun _=>copyScalar s.density
  marked:=s.edgeMember K
  source:=s.points
  labels:=fun _=>s.labels.active
  scale:=fun j=>clockScale s.scaleBank j.val
  bound:=copyScalar s.bRat
  base:=copyScalar s.K
def facePage (K:s.Keys) (o:Fin n) :=
  s.faceAt K o (rfl:s.degreeMax=s.degreeMax) (rfl:s.col.length=s.col.length) (rfl:s.rank=s.rank)
theorem faceAt_public {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r): HEq (s.faceAt K o depth wide ranks) (s.facePage K o) := by
  subst N;subst m;subst r;rfl
theorem cast_ruler_name {X I E:Type} {r r':E→ℕ} {N N':ℕ} (R:r=r') (U:N=N') (j:Fin (N+1))
    (e:E) (q:RulerIndex X I (r e)):
    cast (congrArg₂ (RawMatrix.Columns X I) R U)
      (.inr (j,⟨e,q⟩):RawMatrix.Columns X I r N)=
      (.inr (j.cast (congrArg (·+1) U),⟨e,cast (congrArg (RulerIndex X I) (congrFun R e)) q⟩)) := by
  cases R;cases U;rfl
#print axioms faceAt_public
#print axioms cast_ruler_name
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
