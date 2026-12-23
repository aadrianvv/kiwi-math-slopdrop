import KiwiLean.R412.SearchTapeClockProgram
import KiwiLean.R412.SearchTapeOriginalSender
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapeGuardedPaint
import KiwiLean.R412.SearchStaticRecoveredRow

/-! Precisely the callbacks reached by the real serialized page and its true binary optimizer. This type imports the program but none of its approximation or complexity proofs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
local notation "sh" b => codeSheet C (P).img.points (books).es.data (List.ofFn b)
def KeptSendFee (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)(J:ℕ):Prop :=
  ∀(q:ActiveRecord (TapeStage (C).X M) (C).m),((cart).attempt (C).positive (C).bits A raw (sh b)).1=some(some q)→
    ∀(st:TapeStage (C).X M),q.2=some st→
      let report:=((dev).reportSheet M (C).l q.1 st).1
      let paint:=checkedPaint (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M)
        (fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)) (report.distance (dev).eq)
      ∀rows,paint.1=some(some rows)→((a.senderForCode p s placed bits (List.ofFn b)) report rows).2≤J

end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
def AllSendFees (H:Diagram V E) (h J:ℕ):Prop :=
  ∀(a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(s:a.z.2.key.Script)
    [Nonempty a.z.2.key.Cells](placed:placementBook H a.z.2.key=some p)(bits:Word),
    bits.length=a.n^2→flatAdj bits=edgeVal (rowEdge a.rows)→
    ∀b,a.KeptSendFee p s placed bits b ((a.n+2)^J)
#print axioms AllSendFees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
