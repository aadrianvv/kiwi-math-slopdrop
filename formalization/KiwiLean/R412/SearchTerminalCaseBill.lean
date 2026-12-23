import KiwiLean.R412.SearchTerminalPageCertificate
import KiwiLean.R412.SearchTerminalDynamicBudget
import KiwiLean.R412.SearchMetadataTerminalSetup
import KiwiLean.R412.SearchTapeSenderPresent

/-! The terminal budget is uniform across all physically accepted source
rows, scripts and placements in the same fixed host, not just one
selected winner. All variable size fields are the *actual* emitted
lists. Static and dynamic fee envelopes are added, not conflated. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
variable {V E:Type} [Fintype V] [Fintype E]
structure TerminalCase (H:Diagram V E) (h k:ℕ) where
  a : PriceCase h k
  p : Placement H a.z.2.key
  scr : a.z.2.key.Script
  cells : Nonempty a.z.2.key.Cells
  placed : placementBook H a.z.2.key=some p

namespace TerminalCase
variable {H:Diagram V E} {h k:ℕ} (r:TerminalCase H h k)
def size:=r.a.n
def shape:=r.a.z.2.key
abbrev W:=r.a.terminalSize+1+r.a.terminalDynW
abbrev T:=r.a.terminalTime+r.a.terminalDynT+(3*(r.a.terminalSize+1)+1)
def bill : PageBill := by
  letI:=r.cells
  let a:=r.a;let p:=r.p;let s:=r.scr
  let C:=a.w.toCode p s a.o List.mem_finRange
  let pg:=a.originalPage p s
  let d:=(pg.img.ordinals pg.keys).1
  let sb:=(slotBook d.xs d.es C.l (4096*C.j) pg.img.width).1
  let v:=verifierBooks p
  exact pageBill (f:=v.gaps.data.length) (y:=v.verts.data.length) (t:=v.fresh.data.length)
    pg d sb r.W r.T a.lookupSize (Snapshot.fieldFee a.lookupSize) a.expandedBudget (rangeBill a.terminalSize) (fixBill a.terminalSize)

theorem bill_grows :
    VisitGrowth (fun r:TerminalCase H h k=>r.size) (fun r=>r.bill.cost) := by
  let src:=fun r:TerminalCase H h k=>r.size
  let get:=fun r:TerminalCase H h k=>r.a
  have t:VisitGrowth src (fun r=>r.a.terminalSize):=(PriceCase.terminalSize_grows (h:=h) (k:=k)).pull get
  have l:VisitGrowth src (fun r=>r.a.lookupSize):=(PriceCase.lookupSize_grows (h:=h) (k:=k)).pull get
  have m:VisitGrowth src (fun r=>r.a.m):=(PriceCase.growM (h:=h) (k:=k)).pull get
  have z:VisitGrowth src (fun r=>Snapshot.fieldFee r.a.lookupSize):=(PriceCase.lookupFee_grows (h:=h) (k:=k)).pull get
  have f:VisitGrowth src (fun r=>r.a.expandedBudget):=(PriceCase.growExpandedBudget (h:=h) (k:=k)).pull get
  have d:VisitGrowth src (fun r=>r.a.terminalTime):=(PriceCase.terminalTime_grows (h:=h) (k:=k)).pull get
  have dyn:=@PriceCase.growTerminalDynamic h k
  have Wg:VisitGrowth src (fun r=>r.W):=(t.add (VisitGrowth.const 1)).add (dyn.1.pull get)
  have Tg:VisitGrowth src (fun r=>r.T):=(d.add (dyn.2.pull get)).add
    (((VisitGrowth.const 3).mul (t.add (VisitGrowth.const 1))).add (VisitGrowth.const 1))
  have L:=terminalExtraGrowth (⟨fun r=>r.a.terminalSize,t⟩:Growing src)
  have S:VisitGrowth src (fun r=>r.a.terminalSize*((r.a.terminalSize+4)*(r.a.terminalSize*r.a.terminalSize))):=
    t.mul ((t.add (VisitGrowth.const 4)).mul (t.mul t))
  have ct:VisitGrowth src (fun _=>bookSize H h):=VisitGrowth.const _
  have n:VisitGrowth src (fun r=>r.a.n):=VisitGrowth.self _
  apply PageBill.grows (tag:=shape) (fc:=fun b=>Fintype.card b.Cells)
    (nodes:=fun b=>Fintype.card b.Nodes) (cap:=fun b=>b.scriptCap)
  · intro r;letI:=r.cells;rfl
  · intro r;letI:=r.cells;rfl
  · intro r;letI:=r.cells;rfl
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.terminal_header_span r.p r.scr).1
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).x.trans (r.a.terminal_components).1
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).e.trans (r.a.terminal_components).1
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).i.trans (r.a.terminal_components).1
  · apply t.mono;intro r;letI:=r.cells;have Q:=(r.a.terminal_header_span r.p r.scr).2.2.1;exact Nat.le_trans (Nat.le_add_right ..) Q
  · apply t.mono;intro r;letI:=r.cells;have Q:=(r.a.terminal_header_span r.p r.scr).2.2.2.1;exact Nat.le_trans (Nat.le_add_right ..) Q
  · apply S.mono;intro r;letI:=r.cells;exact r.a.terminal_slot_size r.p r.scr
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.terminal_header_span r.p r.scr).2.1
  · exact Wg
  · exact Tg
  · exact l
  · exact z
  · exact f
  · exact L.2.1
  · exact L.1
  · apply m.mono;intro r;letI:=r.cells;exact (r.a.metadata_flag_sizes r.p r.scr).2.2.2.2
  · apply ct.mono;intro r;letI:=r.cells;exact (verifier_lengths r.p r.placed).2.2.2.2.1
  · apply ct.mono;intro r;letI:=r.cells;exact (verifier_lengths r.p r.placed).2.2.2.1
  · apply ct.mono;intro r;letI:=r.cells;exact (verifier_lengths r.p r.placed).2.2.1
  · exact n
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.terminal_layout_fees r.p r.scr).2.2.2.1
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.terminal_layout_fees r.p r.scr).2.2.2.2
  · apply t.mono;intro r;letI:=r.cells;exact (r.a.terminal_header_span r.p r.scr).2.2.2.2.2.2

#print axioms bill_grows
end TerminalCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
