import KiwiLean.R412.SearchTerminalSubmittedBill
import KiwiLean.R412.SearchTerminalFullGrowth
import KiwiLean.R412.SearchMetadataTerminalInventory
import KiwiLean.R412.SearchTapeSenderPresent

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
open Adaptive BitWork ForestMeter Perturbation.Exact PrivateGrid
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
local notation "cart" => (a).publishedCart p s M
local notation "dev" => (a).publishedReport p s
local notation "SB" => (slotBook (D).xs (D).es (C).l M (OP).img.width).1


theorem submitted_send_bound (bits:Word) (len:bits.length≤(a).n^2) (b:CoinField (C).words)
    (rep:ReportStore (C).X (C).E)
    (rows:List (Fin ((C).l+4)×SplitRows (C).X M))
    (d0:
      PaidBound (a).terminalDynW (a).terminalDynT rep.ordinalAmp ∧
      PaidBound (a).terminalDynW (a).terminalDynT rep.ordinalLong ∧
      (∀ e,PaidBound (a).terminalDynW (a).terminalDynT (rep.ordinalLength (D).es (OP).img.width (dev).edge e)) ∧
      (∀ e x,PaidBound (a).terminalDynW (a).terminalDynT (rep.ordinalScore (D).xs (D).es (OP).img.width (cart).eq (dev).edge e x)) ∧
      (∀ x y,PaidBound (a).terminalDynW (a).terminalDynT (rep.ordinalDist (D).xs (OP).img.width (cart).eq x y)) ∧
      (∀ j i x,(ordinalPaint (D).xs (OP).img.width rows (cart).root ordinalTest ((cart).tag M) j i x).2≤(a).terminalDynT) ∧
      (∀ j,((a).submittedDraw p s b j).1.length≤(C).w ∧
        (slotMeterDraw (D).xs (D).es SB (OP).img.width ((a).submittedDraw p s b) j).2≤(a).terminalDynT)) :
    (((a).senderForCode p s r.placed bits (List.ofFn b)) rep rows).2≤r.fullBudget := by
  have F:=r.submitted_terminal_bill bits len b rep rows d0
  rw [(a).senderForCode_present p s r.placed bits b rep rows]
  have source:(PG).source=(a).sweepSource:=((a).expectedRegisters p s r.placed).src.trans ((a).sweep_code p s).symm
  have reg:(readSupplyRegisters OP).2=registerFee (a).sweepSource:=by
    rw [←(a).expected_original p s,readSupply_fee]
    change registerFee (PG).source=registerFee (a).sweepSource
    rw [source]
  have ord:=(a).setup_dictionary_fee p s
  have geo:=(a).setup_geometry_fee p s r.placed
  have slot:=(a).setup_slot_fee p s
  change (slotBook (D).xs (D).es (C).l M (OP).img.width).2≤terminalSlotBudget (a).terminalSize at slot
  have grid:=((a).grid_register_fees p s r.placed).2
  simp only [PriceCase.submittedWork]
  change _≤r.fullBudget
  rw [reg]
  unfold fullBudget
  omega

#print axioms submitted_send_bound
end TerminalCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
