import KiwiLean.R412.SearchTerminalReachedCaps
import KiwiLean.R412.SearchTerminalSendBill

/-! No user-supplied terminal work assumption remains. The per-row
polynomial is evaluated on actual emitted names, finite host geometry,
raw retained report and live paint/slot fields. Uniformity follows from
finite fixed host shapes and the physical source growth bounds. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter PrivateGrid Stretch.Cone.Run
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h k:ℕ}
namespace TerminalCase
variable (r:TerminalCase H h k)

variable [Nonempty r.a.z.2.key.Cells]
local notation "a" => r.a
local notation "p" => r.p
local notation "s" => r.scr
local notation "C" => (a).w.toCode p s (a).o List.mem_finRange
local notation "OP" => (a).originalPage p s
local notation "PG" => (a).expectedPage H s p
local notation "D" => ((OP).img.ordinals (OP).keys).1
local notation "M" => 4096*(C).j
local notation "X" => (a).z.2.key.Points (X:=Fin (a).n)
local notation "m" => (a).w.numCols
local notation "Nn" => Shape.PreparedRow.levelCount (b:=(a).z.2.key) («X»:=Fin (a).n)
local notation "A" => cutBound Nn (@Fintype.card X (C).xFin)
local notation "cart" => (a).publishedCart p s M
local notation "dev" => (a).publishedReport p s
local notation "sh" b => (a).boundSheet p s b
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer

theorem kept_send_at (bits:Word) (len:bits.length≤(a).n^2) (b:CoinField (C).words)
    (q:ActiveRecord (TapeStage X M) m)
    (live:((cart).attempt (C).positive (a).w.rawWidth A (a).charge.1 (sh b)).1=some (some q))
    (st:TapeStage X M) (kept:q.2=some st)
    (rows:List (Fin ((C).l+4)×SplitRows X M))
    (paint:(checkedPaint (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M)
      (fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)) (((dev).reportSheet M (C).l q.1 st).1.distance (dev).eq)).1=some (some rows)):
    (((a).senderForCode p s r.placed bits (List.ofFn b)) (((dev).reportSheet M (C).l q.1 st).1) rows).2≤r.fullBudget:=by
  exact r.submitted_send_bound bits len b (((dev).reportSheet M (C).l q.1 st).1) rows
    ((a).reached_terminal_caps p s b q live st kept rows paint)
#print axioms kept_send_at
end TerminalCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
