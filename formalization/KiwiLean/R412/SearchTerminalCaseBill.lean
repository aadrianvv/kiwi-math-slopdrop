import KiwiLean.R412.SearchTerminalCaseBase
import KiwiLean.R412.SearchTerminalDynamicBudget
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
open Adaptive BitWork ForestMeter
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h k:ℕ} (r:TerminalCase H h k)
noncomputable section
abbrev W:=r.a.terminalSize+1+r.a.terminalDynW
abbrev T:=r.a.terminalTime+r.a.terminalDynT+(3*(r.a.terminalSize+1)+1)
def bill : PageBill := r.billAt r.W r.T
theorem bill_grows :
    VisitGrowth (fun r:TerminalCase H h k=>r.size) (fun r=>r.bill.cost) := by
  let src:=fun r:TerminalCase H h k=>r.size
  let get:=fun r:TerminalCase H h k=>r.a
  have t:VisitGrowth src (fun r=>r.a.terminalSize):=(PriceCase.terminalSize_grows (h:=h) (k:=k)).pull get
  have d:VisitGrowth src (fun r=>r.a.terminalTime):=(PriceCase.terminalTime_grows (h:=h) (k:=k)).pull get
  have dyn:=@PriceCase.growTerminalDynamic h k
  have Wg:VisitGrowth src (fun r=>r.W):=(t.add (VisitGrowth.const 1)).add (dyn.1.pull get)
  have Tg:VisitGrowth src (fun r=>r.T):=(d.add (dyn.2.pull get)).add
    (((VisitGrowth.const 3).mul (t.add (VisitGrowth.const 1))).add (VisitGrowth.const 1))
  exact billAt_grows _ _ Wg Tg
#print axioms bill_grows
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
