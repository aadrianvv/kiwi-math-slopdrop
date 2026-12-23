import KiwiLean.R412.SearchTapeReportDevice
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataClockBinding

/-! Specialize the report device to one actually emitted immutable page.
Only stored rows, static shape/host data, and the original source index
are read by the construction; a prepared row is not a runtime argument. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Bump.Exact Adaptive
variable {A:Type}
def FinBook.sameKey [DecidableEq A] (d:FinBook A) (w:ℕ) (u v:A):Bool×ℕ:=
  let a:=d.locate w u;let b:=d.locate w v;let e:=ordinalTest a.1 b.1
  (e.1,a.2+b.2+e.2+4)
theorem FinBook.sameKey_spec [DecidableEq A] (d:FinBook A) (w:ℕ) (u v:A):
    ((d.sameKey w u v).1=true↔u=v) ∧ (d.sameKey w u v).2≤
      2*(1+d.data.length*(w+4)+3)+(2*d.data.length+2)+4:=by
  obtain ⟨U,UC⟩:=d.locate_spec w u
  obtain ⟨V,VC⟩:=d.locate_spec w v
  constructor
  · change (ordinalTest _ _).1=true↔_
    rw [ordinalTest_true,U,V];exact d.equiv.symm.injective.eq_iff
  have E:=ordinalTest_work (d.locate w u).1 (d.locate w v).1
  change _+_+_+4≤_
  change (ordinalTest _ _).2≤2*d.data.length+2 at E
  omega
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
theorem reportAt_public {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (book:FinBook b.Cells) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r):HEq (s.reportAt K o book depth wide ranks) (s.cellReport K o book):=by
  subst N;subst m;subst r;rfl
end Snapshot
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
def publishedReport :=
  let Z:=a.pageDims p scr;S.reportAt K a.o (S.ordinals K).1.es Z.1 Z.2.1 Z.2.2
theorem publishedReport_public: HEq (a.publishedReport p scr) (S.cellReport K a.o (S.ordinals K).1.es):=
  S.reportAt_public K a.o _ _ _ _
variable [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p scr a.o List.mem_finRange
theorem publishedReport_fields : (a.publishedReport p scr).Models C.scales C.chart:=by
  let book:=(S.ordinals K).1.es
  have G:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have X:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have Q:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  have F:=a.all_scalars_fit p scr 0
  have rail (e:a.z.2.key.Cells) (x:a.z.2.key.Points (X:=Fin a.n)):=
    snapshot_rail a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits e x (Fin.last _)
  exact ⟨fun y _=>a.publishedFace_reads p scr y,G.1,X.1,K.points.2,book.total,
    fun x z=>(S.pointWire_spec K x z).1,fun e f=>(book.sameKey_spec S.width e f).1,
    ⟨F.2.2.2.1.1,Q.2.2.2.1⟩,⟨F.2.2.2.2.1.1,Q.2.2.2.2.1⟩,
    fun e x=>⟨by change 0<value [false,true];decide,(rail e x).1⟩,fun e=>(rail e (.inl a.o)).2.2.2.1⟩
#print axioms publishedReport_fields
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
