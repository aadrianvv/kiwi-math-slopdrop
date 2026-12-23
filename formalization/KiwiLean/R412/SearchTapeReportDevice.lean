import KiwiLean.R412.SearchTapeSignalBankCost
import KiwiLean.R412.SearchTapeFaceInterface
import KiwiLean.R412.SearchTapeStageMemory
import KiwiLean.R412.SearchMetadataBoardHotFees

/-! The retained LP vector and actual stored previous metric are the
sole dynamic inputs to terminal numerical report construction. All
signed scores, last-site lengths, and all pairwise joint distances
are materialized once, then reread by the physical menu verifier. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation.Exact Adaptive
open Routing.Diagram.Search.BoardMeter
variable {X I E L A:Type} {m M N l:ℕ} {n:E→ℕ}

structure ReportDevice (X I E L:Type) (N m:ℕ) (n:E→ℕ) where
  face:FacePage X I E N m n
  table:X→X→Records X L E×ℕ
  xs:List X
  es:List E
  eq:X→X→Bool×ℕ
  edge:E→E→Bool×ℕ
  rank:E→ℕ×ℕ
  raw:E→X→QRead
  right:E→X×ℕ
  D:QRead
  delta:QRead
  key:ℕ

structure ReportStore (X E:Type) where
  distances:List ((X×X)×Fraction)
  signal:SignalPage X E

def ReportDevice.radAt (p:ReportDevice X I E L N m n) (e:E) (x:X):QRead:=
  let z:=p.right e;let q:=radialWord (p.raw e x) (p.raw e z.1) p.D
  (q.1,z.2+q.2+4)
def ReportDevice.directionsAt (p:ReportDevice X I E L N m n) (M:ℕ) (y:TapeRow m):=
  vectorWord p.radAt (p.face.paidMetric p.rank M y)
def ReportDevice.lastDistance (p:ReportDevice X I E L N m n) (M:ℕ) (y:TapeRow m) (s:TapeStage X M):=
  terminalRead p.table N p.key (p.directionsAt M y) p.face.bound (pageRead p.eq s.costs)
def ReportDevice.reportSheet (p:ReportDevice X I E L N m n) (M l:ℕ) (y:TapeRow m) (s:TapeStage X M):=
  let d:=metricPage p.xs (p.lastDistance M y s)
  let a:=writeSignals M l p.xs p.es p.edge p.eq p.raw p.right p.D p.delta p.face.bound
    (fun e x j u=>p.face.paidPart p.rank M y j e u x)
  ((⟨d.1,a.1⟩:ReportStore X E),d.2+a.2+4)
def ReportStore.distance (p:ReportStore X E) (eq:X→X→Bool×ℕ):=pageRead eq p.distances

variable [Fintype X] [DecidableEq X] [Fintype E]
structure ReportDevice.Models (p:ReportDevice X I E L N m n) (T:Tables X I L E N m n) (Z:Menu X I E A):Prop where
  face:∀y:TapeRow m,y.ok→p.face.Reads T y
  table:Routing.Diagram.Search.BoardMeter.Models T.board p.table
  listed:p.xs=T.vertices
  all:∀u,u∈p.xs
  edges:∀e,e∈p.es
  eq:∀u v,(p.eq u v).1=true↔u=v
  edge:∀u v,(p.edge u v).1=true↔u=v
  D:GoodRead p.D Z.D
  delta:GoodRead p.delta Z.Δ
  raw:∀e x,GoodRead (p.raw e x) (Z.raw e x)
  right:∀e,(p.right e).1=T.right e

theorem ReportDevice.dir_reads (p:ReportDevice X I E L N m n) (T:Tables X I L E N m n)
    (Z:Menu X I E A) (H:p.Models T Z) (M:ℕ) (v:TapeRow m) (ok:v.ok)
    (j:Option (Fin (N+1))) (e:E) (x z:X):
    GoodRead (p.directionsAt M v j e x z) (T.vector M Z.D Z.raw v.point j e x z):=by
  have rad (u:E) (a:X):GoodRead (p.radAt u a) (T.radius Z.D Z.raw u a):=by
    have R:=radialWord_read (H.raw u a) (H.raw u (p.right u).1) H.D
    exact ⟨R.1,R.2.trans (by unfold Tables.radius;rw [H.right])⟩
  cases j with
  | none=>exact vectorWord_read T M v p.face ok (H.face v ok) _ _ _ rad none e x z
  | some i=>exact (p.face.query_reads T p.rank M v ok (H.face v ok) i e false x z).2.2

structure ReportStore.Reads (p:ReportStore X E) (eq:X→X→Bool×ℕ) (edge:E→E→Bool×ℕ)
    (s:Report X E M m):Prop where
  dist:∀x y,CertifiedTape (p.distance eq x y).1 ∧ (p.distance eq x y).1.read=s.d x y
  signal:p.signal.Reads edge eq s.S

theorem ReportDevice.build_reads (p:ReportDevice X I E L N m n) (T:Tables X I L E N m n)
    (Z:Menu X I E A) (H:p.Models T Z) (M l:ℕ) (hm:0<M) (v:TapeRow m) (ok:v.ok) (s:TapeStage X M)
    (can:s.Canonical) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (w c:ℕ) (len:p.xs.length=Fintype.card X)
    (V:∀i e x y,(p.directionsAt M v i e x y).1.width≤w ∧ (p.directionsAt M v i e x y).2≤c)
    (WB:p.face.bound.1.width≤w) (CB:p.face.bound.2≤c):
    let stage:=s.mean hm p.eq tag
    (p.reportSheet M l v s).1.Reads p.eq p.edge (Z.report T l ⟨v.point,some stage,0⟩ stage):=by
  intro stage
  let d:=p.directionsAt M v;let f:=p.lastDistance M v s;let z:=metricPage p.xs f
  have R:=p.dir_reads T Z H M v ok
  have V' (i e x y):(d i e x y).1.valid ∧ (d i e x y).1.width≤w ∧ (d i e x y).2≤c:=⟨(R ..).1,V ..⟩
  have src:∀x,x∈T.vertices:=H.listed ▸ H.all
  have fv (x y:X): (f x y).1.read=T.terminal Z.D Z.raw v.point stage x y:=
    tableTerminal_spec T p.table H.table src v.point stage Z.raw Z.D p.face.bound (H.face v ok).bound.2 d
      (fun i e x z=>(R i e x z).2) (pageRead p.eq s.costs) (fun u z=>⟨(can.read p.eq u z).1,rfl⟩)
      w c p.key V' WB CB x y
  refine ⟨?_,writeSignals_read T M l v.point Z.D Z.Δ Z.raw Z.forbidden p.xs p.es H.all H.edges len
    p.edge p.eq H.edge H.eq p.raw p.right p.D p.delta p.face.bound _ H.D H.delta (H.face v ok).bound H.raw H.right
    (fun e x j u=>(p.face.query_reads T p.rank M v ok (H.face v ok) j e u x x).2.1)⟩
  intro x y
  have P:(pageRead p.eq z.1 x y).1=(pack (f x y).1).1:=metricPage_lookup p.xs H.all p.eq H.eq f x y
  exact ⟨P ▸ certified_pack _,(congrArg Fraction.read P).trans ((pack_read _).trans (fv x y))⟩

#print axioms ReportDevice.dir_reads
#print axioms ReportDevice.build_reads
end KiwiLean.R412.BitWork
