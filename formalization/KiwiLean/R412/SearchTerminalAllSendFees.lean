import KiwiLean.R412.SearchTerminalKeptBill
import KiwiLean.R412.SearchTapeSendContract

/-! No user-supplied terminal work assumption remains. The per-row
polynomial is evaluated on actual emitted names, finite host geometry,
raw retained report and live paint/slot fields. Uniformity follows from
finite fixed host shapes and the physical source growth bounds. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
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
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer

theorem keptSend_bound (bits:Word) (len:bits.length≤(a).n^2) (b:CoinField (C).words):
    (a).KeptSendFee p s r.placed bits b r.fullBudget := by
  dsimp only [PriceCase.KeptSendFee,codeKeeps]
  intro q live st kept rows paint
  exact r.kept_send_at bits len b q live st kept rows paint

theorem keptSend_bound_at (v:Placement H r.a.z.2.key) (hv:placementBook H r.a.z.2.key=some v)
    (bits:Word) (len:bits.length≤(a).n^2)
    (b:CoinField ((a).w.toCode v s (a).o List.mem_finRange).words):
    (a).KeptSendFee v s hv bits b r.fullBudget := by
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
  intro q live st kept report draw rows paint
  exact (B q live st kept rows paint).trans (cost r)

#print axioms all_terminal_send_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
