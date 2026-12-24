import KiwiLean.R412.SearchTerminalCaseBill
import KiwiLean.R412.SearchMetadataGeometryBound
import KiwiLean.R412.SearchMetadataOrdinalLabels
import KiwiLean.R412.SearchStaticSweepScan

/-! The terminal's entire per-candidate bound has host-uniform polynomial
growth, including the actual finite topology inventory, immutable arrays
and random-field address book. No semantic success hypothesis enters this
pure growth statement. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter

def terminalSlotBudget (t:ℕ):=slotBookFee t t t t t
theorem terminalSlotBudget_grows {A:Type} {s:A→ℕ} (u:Growing s) :
    VisitGrowth s (fun a=>terminalSlotBudget (u.read a)):=by
  let rb (n:Growing s):=8*(n+1)^2*(u+1)+3
  let pr (a b:Growing s):=(1+a*((4*b+1)+2*b+4))*(u+1)+4
  exact (rb (u+4)+rb u+pr u u+pr (u+4) (u*u)+pr u ((u+4)*(u*u))+7).bound

variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h k:ℕ}
namespace TerminalCase
variable (r:TerminalCase H h k)
def fullBudget :=
  registerFee r.a.sweepSource+r.a.ordinalBuildBudget+r.a.geometryAllowance H+
    terminalSlotBudget r.a.terminalSize+(3*(r.a.terminalSize+1)+1)+r.bill.cost+12

theorem fullBudget_grows :
    VisitGrowth (fun r:TerminalCase H h k=>r.size) (fun r=>r.fullBudget) := by
  let src:=fun r:TerminalCase H h k=>r.size
  let get:=fun r:TerminalCase H h k=>r.a
  have t:VisitGrowth src (fun r=>r.a.terminalSize):=(PriceCase.terminalSize_grows (h:=h) (k:=k)).pull get
  have Rs:VisitGrowth (PriceCase.srcSize h k) (fun a:PriceCase h k=>a.sweepSource.size):=@PriceCase.sweepSource_size h k
  have Rr:VisitGrowth (fun a:PriceCase h k=>a.sweepSource.size) (fun a=>registerFee a.sweepSource):=by
    obtain ⟨j,J⟩:=registerFee_growth
    exact ⟨j,fun a=>J a.sweepSource⟩
  have R:PriceCase.Grow (fun a:PriceCase h k=>registerFee a.sweepSource):=
    @VisitGrowth.trans (PriceCase h k) (PriceCase.srcSize h k) (fun a=>a.sweepSource.size)
      (fun a=>registerFee a.sweepSource) Rs Rr
  have o:VisitGrowth src (fun r=>r.a.ordinalBuildBudget):=(PriceCase.growOrdinalBuild (h:=h) (k:=k)).pull get
  have g:VisitGrowth src (fun r=>r.a.geometryAllowance H):=(PriceCase.growGeometry (h:=h) (k:=k) H).pull get
  have s:=terminalSlotBudget_grows (⟨fun r:TerminalCase H h k=>r.a.terminalSize,t⟩:Growing src)
  have w:=((VisitGrowth.const 3).mul (t.add (VisitGrowth.const 1))).add (VisitGrowth.const 1)
  have R0:VisitGrowth src (fun r:TerminalCase H h k=>registerFee r.a.sweepSource):=R.pull get
  have B:VisitGrowth src (fun r:TerminalCase H h k=>r.bill.cost):=bill_grows (H:=H) (h:=h) (k:=k)
  have S:VisitGrowth src (fun r:TerminalCase H h k=>terminalSlotBudget r.a.terminalSize):=s
  have W:VisitGrowth src (fun r:TerminalCase H h k=>3*(r.a.terminalSize+1)+1):=w
  change VisitGrowth src (fun r:TerminalCase H h k=>registerFee r.a.sweepSource+r.a.ordinalBuildBudget+
    r.a.geometryAllowance H+terminalSlotBudget r.a.terminalSize+(3*(r.a.terminalSize+1)+1)+r.bill.cost+12)
  exact ((((((R0.add o).add g).add S).add W).add B).add (VisitGrowth.const 12))

#print axioms fullBudget_grows
end TerminalCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
