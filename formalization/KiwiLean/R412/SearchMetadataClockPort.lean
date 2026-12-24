import KiwiLean.R412.SearchMetadataFacePort
import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchMetadataBoardHotFees
import KiwiLean.R412.SearchTapeClockInputs
import KiwiLean.R412.SearchTapeFaceInterface
/-! An actual cart built from the immutable, graph-free output cell.
The source equality test locates both physical names and compares their
ordinals. The profile uses paid live selected strips; the mask uses the
raw signed-LP distances, not the normalized pseudometric. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork BoardMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
def pointsBook (K:s.Keys):FinBook (b.Points (X:=Fin n)):=⟨s.points,K.points.1,K.points.2⟩
def pointWire (K:s.Keys) (x y:b.Points (X:=Fin n)):Bool×ℕ:=
  let b:=s.pointsBook K
  let u:=b.locate s.width x;let v:=b.locate s.width y;let t:=ordinalTest u.1 v.1
  (t.1,u.2+v.2+t.2+4)
theorem pointWire_spec (K:s.Keys) (x y:b.Points (X:=Fin n)):
    ((s.pointWire K x y).1=true↔x=y) ∧ (s.pointWire K x y).2≤
      2*(1+s.points.length*(s.width+4)+3)+(2*s.points.length+2)+4:=by
  let d:=s.pointsBook K
  have U:=d.locate_spec s.width x;have V:=d.locate_spec s.width y
  have D:=ordinalTest_work (d.locate s.width x).1 (d.locate s.width y).1
  change ((ordinalTest _ _).1=true↔_) ∧ _ 
  constructor
  · rw [ordinalTest_true,U.1,V.1];exact d.equiv.symm.injective.eq_iff
  · change (d.locate s.width x).2+(d.locate s.width y).2+
      (ordinalTest (d.locate s.width x).1 (d.locate s.width y).1).2+4≤_
    have UX:(d.locate s.width x).2≤1+s.points.length*(s.width+4)+3:=U.2
    have VY:(d.locate s.width y).2≤1+s.points.length*(s.width+4)+3:=V.2
    have T:(ordinalTest (d.locate s.width x).1 (d.locate s.width y).1).2≤2*s.points.length+2:=D
    omega
def globalMember (K:s.Keys) (i:I) (x:b.Points (X:=Fin n)):Bool×ℕ:=by
  letI:=s.keyLabelEq K
  exact flagRead s.labels.point s.width (i,x)
theorem globalMember_spec [DecidableEq I] (K:s.Keys) (i:I) (x:b.Points (X:=Fin n)):
    s.globalMember K i x=flagRead s.labels.point s.width (i,x):=by
  unfold globalMember;rw [show s.keyLabelEq K=‹DecidableEq I› from Subsingleton.elim ..]
def cartAt {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (M:ℕ) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r) : ClockCart (b.Points (X:=Fin n)) I m where
  xs:=s.points
  names:=s.labels.active
  root:=.inl o
  eq:=s.pointWire K
  mass:=fun _=>copyScalar s.density
  support:=s.globalMember K
  bound:=copyScalar s.bRat
  base:=copyScalar s.K
  scale:=clockScale s.scaleBank
  baseAt j x y:=let a:=s.keyedBase K j x y;(a.1.cast wide,a.2)
  extraAt j i u x y:=let a:=s.keyedExtra K j i u x y;(a.1.cast wide,a.2)
  profile y j x z:=
    let f:=s.faceAt K o depth wide ranks
    let r:=savedCount s.axes s.width
    atLevel N j (fun i=>profileRead (b.boardDeckRead s.board s.width) (f.paidMetric r M y i) f.bound x z) zeroTape
  blocked y j x:=
    let f:=s.faceAt K o depth wide ranks
    atLevel N j (fun i=>blockRead (b.boardDeckRead s.board s.width) s.points (f.rawDistance y i) (lambdaWord M f.bound) x) false
def cellCart (K:s.Keys) (o:Fin n) (M:ℕ) :=
  s.cartAt K o M (rfl:s.degreeMax=s.degreeMax) (rfl:s.col.length=s.col.length) (rfl:s.rank=s.rank)
theorem cartAt_public {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (M:ℕ) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r): HEq (s.cartAt K o M depth wide ranks) (s.cellCart K o M) := by
  subst N;subst m;subst r;rfl
#print axioms pointWire_spec
#print axioms cartAt_public
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
