import KiwiLean.R412.SearchTerminalReachedBill
import KiwiLean.R412.SearchMetadataTerminalInventory
import KiwiLean.R412.SearchTapeSendContract
import KiwiLean.R412.SearchTapeSenderPresent

/-! No user-supplied terminal work assumption remains. The per-row
polynomial is evaluated on actual emitted names, finite host geometry,
raw retained report and live paint/slot fields. Uniformity follows from
finite fixed host shapes and the physical source growth bounds. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {h k:ℕ}
namespace TerminalCase
variable (r:TerminalCase H h k)
def fullBudget :=
  registerFee r.a.sweepSource+r.a.ordinalBuildBudget+r.a.geometryAllowance H+
    slotCost r.a.terminalSize+(3*(r.a.terminalSize+1)+1)+r.bill.cost+12

theorem fullBudget_grows :
    VisitGrowth (fun r:TerminalCase H h k=>r.size) (fun r=>r.fullBudget) := by
  let src:=fun r:TerminalCase H h k=>r.size
  let get:=fun r:TerminalCase H h k=>r.a
  have t:VisitGrowth src (fun r=>r.a.terminalSize):=(PriceCase.terminalSize_grows (h:=h) (k:=k)).pull get
  have R:PriceCase.Grow (h:=h) (k:=k) (fun a=>registerFee a.sweepSource):=
    PriceCase.sweepSource_size.trans (registerFee_growth.pull (fun a=>a.sweepSource))
  have o:VisitGrowth src (fun r=>r.a.ordinalBuildBudget):=(PriceCase.growOrdinalBuild (h:=h) (k:=k)).pull get
  have g:VisitGrowth src (fun r=>r.a.geometryAllowance H):=(PriceCase.growGeometry (h:=h) (k:=k) H).pull get
  have s:=slotCostG (⟨fun r:TerminalCase H h k=>r.a.terminalSize,t⟩:Growing src)
  have w:=((VisitGrowth.const 3).mul (t.add (VisitGrowth.const 1))).add (VisitGrowth.const 1)
  exact ((((((R.pull get).add o).add g).add s).add w).add bill_grows).add (VisitGrowth.const 12)

variable [Nonempty r.a.z.2.key.Cells]
local notation "a" => r.a
local notation "p" => r.p
local notation "s" => r.scr
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "OP" => a.originalPage p s
local notation "PG" => a.expectedPage H s p
local notation "D" => (OP.img.ordinals OP.keys).1
local notation "M" => 4096*C.j

theorem keptSend_bound (bits:Word) (len:bits.length≤a.n^2) (b:CoinField C.words):
    a.KeptSendFee p s r.placed bits b r.fullBudget := by
  intro q live st kept rows paint
  let rep:=(a.publishedReport p s).reportSheet M C.l q.1 st
  have F:=r.reached_bill bits len b q live st kept rows paint
  rw [a.senderForCode_present p s r.placed bits b rep.1 rows]
  have source:PG.source=a.sweepSource:=(a.expectedRegisters p s r.placed).src.trans (a.sweep_code p s).symm
  have reg:(readSupplyRegisters OP).2=registerFee a.sweepSource:=by
    rw [←a.expected_original p s,readSupply_fee,source]
  have ord:=a.setup_dictionary_fee p s
  have geo:=a.setup_geometry_fee p s r.placed
  have slot:=a.setup_slot_fee p s
  have grid:=(a.grid_register_fees p s r.placed).2
  simp only [PriceCase.submittedWork]
  change _≤r.fullBudget
  rw [reg]
  unfold fullBudget
  omega

theorem keptSend_bound_at (v:Placement H r.a.z.2.key) (hv:placementBook H r.a.z.2.key=some v)
    (bits:Word) (len:bits.length≤a.n^2)
    (b:CoinField (a.w.toCode v s a.o List.mem_finRange).words):
    a.KeptSendFee v s hv bits b r.fullBudget := by
  have ve:=r.unique_placement v hv
  subst v
  exact r.keptSend_bound bits len b

#print axioms keptSend_bound
end TerminalCase

theorem all_terminal_send_fees (H:Diagram V E) (h:ℕ):∃J,AllSendFees H h J := by
  obtain ⟨J,cost⟩:=TerminalCase.fullBudget_grows (H:=H) (h:=h) (k:=fixedNamePower h)
  refine ⟨J,?_⟩
  intro a p s cells placed bits len _ b
  let r:TerminalCase H h (fixedNamePower h):=⟨a,s,cells,⟨p,placed⟩⟩
  have B:=r.keptSend_bound_at p placed bits len.le b
  intro q live st kept rows paint
  exact (B q live st kept rows paint).trans (cost r)

#print axioms all_terminal_send_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
