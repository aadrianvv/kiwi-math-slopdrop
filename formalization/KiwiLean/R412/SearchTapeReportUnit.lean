import KiwiLean.R412.SearchTapeReportStore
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

end KiwiLean.R412.BitWork
