import KiwiLean.R412.SearchTerminalCapsOfFields
import KiwiLean.R412.SearchTapeDrawFees

/-! The dynamic budget is instantiated on the exact retained LP record
and successfully generated finite paint table. This is the final dynamic
input envelope to the real page-terminal verifier. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation ForestMeter ReportPrice
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "OP" => a.originalPage p s
local notation "PG" => a.expectedPage H s p
local notation "D" => ((OP).img.ordinals (OP).keys).1
local notation "M" => 4096*(C).j
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "m" => a.w.numCols
local notation "Nn" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound Nn (@Fintype.card X (C).xFin)
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource
local notation "SB" => (slotBook (D).xs (D).es (C).l M (OP).img.width).1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b

theorem reached_terminal_caps (b:CoinField (C).words)
    (q:ActiveRecord (TapeStage X M) m)
    (live:((cart).attempt (C).positive a.w.rawWidth A a.charge.1 (sh b)).1=some (some q))
    (st:TapeStage X M) (kept:q.2=some st)
    (rows:List (Fin ((C).l+4)×SplitRows X M))
    (paint:(checkedPaint (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M)
      (fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)) (((dev).reportSheet M (C).l q.1 st).1.distance (dev).eq)).1=some (some rows)):
    let rep:=((dev).reportSheet M (C).l q.1 st).1
    let W:=a.terminalDynW
    let T:=a.terminalDynT
    PaidBound W T rep.ordinalAmp ∧ PaidBound W T rep.ordinalLong ∧
    (∀ e,PaidBound W T (rep.ordinalLength (D).es (OP).img.width (dev).edge e)) ∧
    (∀ e x,PaidBound W T (rep.ordinalScore (D).xs (D).es (OP).img.width (cart).eq (dev).edge e x)) ∧
    (∀ x y,PaidBound W T (rep.ordinalDist (D).xs (OP).img.width (cart).eq x y)) ∧
    (∀ j i x,(ordinalPaint (D).xs (OP).img.width rows (cart).root ordinalTest ((cart).tag M) j i x).2≤T) ∧
    (∀ j,(a.submittedDraw p s b j).1.length≤(C).w ∧
      (slotMeterDraw (D).xs (D).es SB (OP).img.width (a.submittedDraw p s b) j).2≤T) := by
  dsimp only
  have R:=a.reachedFees p s b q live st kept
  obtain ⟨L,N⟩:=(a.reachedPaint p s b q live st kept).2 rows paint
  exact a.terminal_caps_of_fields p s b ((dev).reportSheet M (C).l q.1 st).1 rows R.2.1 R.2.2
    L N (a.pageAddressFees p s).2.2.2 (a.actual_draw_fees p s b).2

#print axioms reached_terminal_caps
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
