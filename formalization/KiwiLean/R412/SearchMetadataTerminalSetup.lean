import KiwiLean.R412.SearchMetadataTerminalScalars
import KiwiLean.R412.SearchMetadataVerifierBooks
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "PG" => a.originalPage p scr
local notation "S" => (PG).img
local notation "D" => ((S).ordinals (PG).keys).1
local notation "C" => a.w.toCode p scr a.o List.mem_finRange
local notation "B" => a.z.2.key
private theorem lists0 :
    (PG).tile.edges.length=Fintype.card (B).Cells ∧ (PG).tile.picks.length=scr.1.val:=by
  constructor
  · change (B).standardWords.edges.length=_
    simp only [Shape.standardWords,Finset.length_toList,Finset.card_univ]
  · change (physicalRange scr.1.val).1.length=_
    rw [physicalRange_val,List.length_finRange]
theorem terminal_slot_size :
    let t:=a.terminalSize;let m:=4096*(C).j
    (slotBook (D).xs (D).es (C).l m (S).width).1.data.length≤t*((t+4)*(t*t)):=by
  let t:=a.terminalSize
  have P:=a.terminal_header_span p scr
  have I:=(a.terminal_components).1
  have U:=a.actual_lookup_extent p scr
  have J:(D).es.data.length≤t:=U.e.trans I
  have V:(D).xs.data.length≤t:=U.x.trans I
  have L:(C).l+3≤t:=P.2.2.1
  have M:4096*(C).j+2≤t:=P.2.2.2.1
  dsimp only
  rw [(slotBook_spec (D).xs (D).es (C).l (4096*(C).j) (S).width).2.1]
  unfold slotAddressCount;gcongr <;> omega
theorem terminal_layout_fees :
    let t:=a.terminalSize
    ((S).testDesk D ((C).l+1)).2≤a.expandedBudget ∧
    ((S).ordinalForms D).2≤terminalRangeBill t ∧
    (physicalRange (D).xs.data.length).2+(planRows (D).es (S).width (PG).tile.edges).2≤fixBill t ∧
    (planRows (D).es (S).width (PG).tile.edges).1.length≤t ∧ (PG).tile.picks.length≤t :=by
  let t:=a.terminalSize;let c:=Fintype.card (B).Cells
  have P:=a.terminal_header_span p scr;have I:=(a.terminal_components).1;have U:=a.actual_lookup_extent p scr
  have X:(D).xs.data.length≤t:=U.x.trans I;have E:(D).es.data.length≤t:=U.e.trans I
  have W:(S).width≤t:=P.2.1;have H:c≤t:=P.2.2.2.2.2.1
  have HB:(B).scriptCap≤t:=(finiteFlags_le (B)).2.2.2.trans (a.terminal_components).2.2.2.2.1
  have b:=a.lists0 p scr;have N:(PG).tile.edges.length≤t:=b.1.le.trans H
  have L:=a.preflightHead_actual p scr
  have J:(C).l+1=a.preflightHead.1.l+1:=congrArg (·+1) L.2.1.symm
  have G:=planRows_spec (D).es (S).width (PG).tile.edges
  dsimp only
  refine ⟨?_,?_,?_,?_,b.2.le.trans P.2.2.2.2.2.2⟩
  · rw [J];exact a.test_output_fee p scr
  · apply (writePanel_fee (D).es scr (S).width).trans
    dsimp only [terminalRangeBill,writeCost,cellCost];gcongr
  · apply (Nat.add_le_add (physicalRange_cost _) G.2).trans
    dsimp only [fixBill,writeCost];gcongr
  · exact ((congrArg List.length G.1).trans (List.length_map ..)).le.trans N
#print axioms terminal_slot_size
#print axioms terminal_layout_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
