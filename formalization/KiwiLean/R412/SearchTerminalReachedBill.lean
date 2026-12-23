import KiwiLean.R412.SearchTerminalCaseBill
import KiwiLean.R412.SearchTerminalReachedCaps
import KiwiLean.R412.SearchMetadataTerminalHeader

/-! Every actual reached terminal is bounded by the named PageBill
certificate. All dynamic queries are bound on the same retained LP and
paint records, and all static queries use the physical original page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation ForestMeter
variable {h k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (r:TerminalCase H h k)
variable [Nonempty r.a.z.2.key.Cells]
local notation "a" => r.a
local notation "p" => r.p
local notation "s" => r.scr
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "OP" => a.originalPage p s
local notation "PG" => a.expectedPage H s p
local notation "D" => (OP.img.ordinals OP.keys).1
local notation "M" => 4096*C.j
local notation "A" => cutBound C.N (Fintype.card C.X)
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "SB" => (slotBook D.xs D.es C.l M OP.img.width).1
local notation "ARR" => (measuredFinish (verifierBooks p) D.xs D.es OP.img.width OP.img.rulers OP.img.sockets OP.origin).1
local notation "sh" b => codeSheet C PG.img.points (PG.img.ordinals PG.keys).1.es.data (List.ofFn b)

theorem reached_bill (bits:Word) (len:bits.length≤a.n^2) (b:CoinField C.words)
    (q:ActiveRecord (TapeStage C.X M) C.m)
    (live:(cart.attempt C.positive C.bits A a.charge.1 (sh b)).1=some(some q))
    (st:TapeStage C.X M) (kept:q.2=some st)
    (rows:List (Fin (C.l+4)×SplitRows C.X M))
    (paint:(checkedPaint C.positive cart.xs cart.root cart.eq (cart.tag M)
      (fun j v i x=>(sh b).paintWord cart.eq (j,v,i,x)) ((dev.reportSheet M C.l q.1 st).1.distance dev.eq)).1=some(some rows)) :
    (pageTerminal OP D (dev.reportSheet M C.l q.1 st).1 cart.eq dev.edge ARR rows cart.root ordinalTest (cart.tag M) SB
       (a.submittedDraw p s b) (a.submittedGrid p s) bits).2≤r.bill.cost := by
  let rep:=(dev.reportSheet M C.l q.1 st).1
  let P:Paint D.xs.Id C.l M:=fun j i x=>(ordinalPaint D.xs OP.img.width rows cart.root ordinalTest (cart.tag M) j i x).1
  let Y:D.es.Id→Finset D.xs.Id:=fun e=>Finset.univ.filter (fun x=>(OP.img.ordinalForbidden D e x).1=true)
  let σ:=Carrier.grid D.xs.equiv.symm D.es.equiv.symm (a.expectedLottery p s b).2.2
  have d0:=a.reached_terminal_caps p s b q live st kept rows paint
  have L:=a.actual_lookup_fees p s
  have S:=a.terminal_static_scalars p s
  have E:=a.terminal_layout_fees p s
  have hs:=a.terminal_header_span p s
  have comp:=a.terminal_components
  have WW:64≤r.W:=by dsimp only [W];omega
  have TT:1≤r.T:=by dsimp only [T];omega
  have ws:a.terminalSize+1≤r.W:=Nat.le_add_right ..
  have wd:a.terminalDynW≤r.W:=Nat.le_add_left ..
  have td:a.terminalDynT≤r.T:=by dsimp only [T];omega
  have ts:normalizedCap a.terminalSize≤r.T:=by dsimp only [T,PriceCase.terminalTime];omega
  have tl:Snapshot.fieldFee a.lookupSize≤r.T:=by dsimp only [T,PriceCase.terminalTime];omega
  have growW:C.w+1≤r.W:=(a.terminal_grid_width p s).trans ws
  have tstatic:a.terminalTime≤r.T:=by dsimp only [T];omega
  have header i:=bound_weaken (a.terminal_header_words p s i) ws tstatic
  have mg:M+2≤r.W:=hs.2.2.2.1.trans (by omega)
  have ch:frozenCellBill (Fintype.card a.z.2.key.Nodes) (Fintype.card a.z.2.key.Cells)
      (Fintype.card a.z.2.key.Cells+1)≤r.T:=
    (hostCharge_le a.z.2.key).trans (comp.2.2.2.2.2.2.1.trans (by dsimp only [T,PriceCase.terminalTime];omega))
  have cm:intTapeBill M 1≤r.T:=by
    have x:M≤a.terminalSize:=(Nat.le_add_right M 2).trans hs.2.2.2.1
    have c:intTapeBill M 1≤fixedInt a.terminalSize:=PriceCase.intBillMono (r:=1) (v:=1) x le_rfl
    exact c.trans (by dsimp only [T,PriceCase.terminalTime];omega)
  have gl:(a.submittedGrid p s).1.length=C.w+1:=
    (congrArg List.length (cloneWord_val _).1).trans (a.expectedRegisters p s r.placed).gridLength
  have gc:(a.submittedGrid p s).2≤r.T:=by
    unfold PriceCase.submittedGrid
    rw [(cloneWord_val _).2,(a.expectedRegisters p s r.placed).gridLength]
    have cc:C.w+1≤a.terminalSize+1:=a.terminal_grid_width p s
    dsimp only [T];omega
  have F:=@pageTerminal_bill h a.n V E ‹Fintype V› ‹Fintype E› H a.z s OP D rep cart.eq dev.edge
    M (verifierBooks p).gaps.data.length (verifierBooks p).verts.data.length (verifierBooks p).fresh.data.length
    ARR rows cart.root ordinalTest (cart.tag M) SB
    (a.submittedDraw p s b) (a.submittedGrid p s) bits len (2^C.w) P Y σ r.W r.T a.lookupSize (Snapshot.fieldFee a.lookupSize)
    a.expandedBudget (terminalRangeBill a.terminalSize) (fixBill a.terminalSize) WW TT rfl (fun _ _ _=>rfl)
    (fun e x=>by simp [Y]) (a.submittedGrid_value p s r.placed) (a.submittedDraw_value p s b)
    (bound_weaken d0.1 wd td) (bound_weaken d0.2.1 wd td)
    (fun e=>bound_weaken (d0.2.2.1 e) wd td)
    (fun e x=>bound_weaken (d0.2.2.2.1 e x) wd td)
    (fun x y=>bound_weaken (d0.2.2.2.2.1 x y) wd td)
    (fun i=>bound_weaken (S.1 i) ws ts) (bound_weaken S.2.1 ws ts)
    (fun j=>((d0.2.2.2.2.2.2 j).1).trans (by omega)) (gl.le.trans growW)
    (fun j i x=>(d0.2.2.2.2.2.1 j i x).trans td)
    (fun e x=>(L.forbid e x).trans tl) (fun j=>((d0.2.2.2.2.2.2 j).2).trans td) gc
    (fun x=>(L.aux x).trans tl) (fun e x=>(L.port e x).trans tl)
    (fun x=>(L.tag x).trans tl) (fun i x=>(L.point i x).trans tl)
    (fun i=>(L.active i).trans tl) (fun i=>(L.anchor i).trans tl)
    ch (bound_weaken S.2.2.1 ws ts) (bound_weaken S.2.2.2.1 ws ts) (bound_weaken S.2.2.2.2 ws ts)
    mg cm header E.1 E.2.1 E.2.2.1 L.dist L.distFee
  simpa only [bill,billAt] using F

#print axioms reached_bill
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
