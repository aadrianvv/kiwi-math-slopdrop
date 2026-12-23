import KiwiLean.R412.SearchTerminalPageCertificate
import KiwiLean.R412.SearchMetadataTerminalSetup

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
  scr : a.z.2.key.Script
  cells : Nonempty a.z.2.key.Cells
  admits : ∃p:Placement H a.z.2.key,placementBook H a.z.2.key=some p

namespace TerminalCase
variable {H:Diagram V E} {h k:ℕ} (r:TerminalCase H h k)
def p : Placement H r.a.z.2.key := Classical.choose r.admits
omit [Fintype V] [Fintype E] in
theorem placed : placementBook H r.a.z.2.key=some r.p := Classical.choose_spec r.admits
omit [Fintype V] [Fintype E] in
theorem unique_placement (v:Placement H r.a.z.2.key) (hv:placementBook H r.a.z.2.key=some v) :
    v=r.p := Option.some.inj (hv.symm.trans r.placed)
def size:=r.a.n
def shape:=r.a.z.2.key
def billAt (W T:ℕ) : PageBill := by
  letI:=r.cells
  let a:=r.a;let p:=r.p;let s:=r.scr
  let C:=a.w.toCode p s a.o List.mem_finRange
  let pg:=a.originalPage p s
  let d:=(pg.img.ordinals pg.keys).1
  let sb:=(slotBook d.xs d.es C.l (4096*C.j) pg.img.width).1
  let v:=verifierBooks p
  exact pageBill (f:=v.gaps.data.length) (y:=v.verts.data.length) (t:=v.fresh.data.length)
    pg d sb W T a.lookupSize (Snapshot.fieldFee a.lookupSize) a.expandedBudget (terminalRangeBill a.terminalSize) (fixBill a.terminalSize)

theorem billAt_grows (W T:TerminalCase H h k→ℕ)
    (Wg:VisitGrowth (fun r=>r.size) W) (Tg:VisitGrowth (fun r=>r.size) T):
    VisitGrowth (fun r:TerminalCase H h k=>r.size) (fun r=>(r.billAt (W r) (T r)).cost) := by
  let src:=fun r:TerminalCase H h k=>r.size
  let get:=fun r:TerminalCase H h k=>r.a
  have t:VisitGrowth src (fun r=>r.a.terminalSize):=(PriceCase.terminalSize_grows (h:=h) (k:=k)).pull get
  have l:VisitGrowth src (fun r=>r.a.lookupSize):=(PriceCase.lookupSize_grows (h:=h) (k:=k)).pull get
  have m:VisitGrowth src (fun r=>r.a.m):=(PriceCase.growM (h:=h) (k:=k)).pull get
  have z:VisitGrowth src (fun r=>Snapshot.fieldFee r.a.lookupSize):=(PriceCase.lookupFee_grows (h:=h) (k:=k)).pull get
  have f:VisitGrowth src (fun r=>r.a.expandedBudget):=(PriceCase.growExpandedBudget (h:=h) (k:=k)).pull get
  have L:=terminalExtraGrowth (⟨fun r:TerminalCase H h k=>r.a.terminalSize,t⟩:Growing src)
  have S:VisitGrowth src (fun r=>r.a.terminalSize*((r.a.terminalSize+4)*(r.a.terminalSize*r.a.terminalSize))):=
    t.mul ((t.add (VisitGrowth.const 4)).mul (t.mul t))
  have ct:VisitGrowth src (fun _=>bookSize H h):=VisitGrowth.const _
  have n:VisitGrowth src (fun r=>r.a.n):=VisitGrowth.self _
  apply PageBill.grows (fun r:TerminalCase H h k=>r.billAt (W r) (T r)) (tag:=shape) (fc:=fun b=>Fintype.card b.Cells)
    (nodes:=fun b=>Fintype.card b.Nodes) (cap:=fun b=>b.scriptCap)
  · intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;rfl
  · intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;rfl
  · intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;rfl
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.terminal_header_span r.p r.scr).1
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).x.trans (r.a.terminal_components).1
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).e.trans (r.a.terminal_components).1
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.actual_lookup_extent r.p r.scr).i.trans (r.a.terminal_components).1
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;have Q:=(r.a.terminal_header_span r.p r.scr).2.2.1;exact Nat.le_trans (Nat.le_add_right ..) Q
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;have Q:=(r.a.terminal_header_span r.p r.scr).2.2.2.1;exact Nat.le_trans (Nat.le_add_right ..) Q
  · apply S.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact r.a.terminal_slot_size r.p r.scr
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.terminal_header_span r.p r.scr).2.1
  · exact Wg
  · exact Tg
  · exact l
  · exact z
  · exact f
  · exact L.2.1
  · exact L.1
  · apply m.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.metadata_flag_sizes r.p r.scr).2.2.2.2
  · apply ct.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (verifier_lengths r.p r.placed).2.2.2.2.1
  · apply ct.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (verifier_lengths r.p r.placed).2.2.2.1
  · apply ct.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (verifier_lengths r.p r.placed).2.2.1
  · exact n
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.terminal_layout_fees r.p r.scr).2.2.2.1
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.terminal_layout_fees r.p r.scr).2.2.2.2
  · apply t.mono;intro r;let _ : Nonempty r.a.z.2.key.Cells:=r.cells;exact (r.a.terminal_header_span r.p r.scr).2.2.2.2.2.2

#print axioms billAt_grows
end TerminalCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
