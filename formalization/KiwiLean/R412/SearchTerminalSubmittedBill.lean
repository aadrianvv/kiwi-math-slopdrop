import KiwiLean.R412.SearchTerminalCaseBill
import KiwiLean.R412.SearchMetadataSubmittedDraw
import KiwiLean.R412.SearchMetadataTerminalHeader
import KiwiLean.R412.SearchMetadataRegisterFinish

/-! Every actual reached terminal is bounded by the named PageBill
certificate. All dynamic queries are bound on the same retained LP and
paint records, and all static queries use the physical original page. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid ForestMeter
variable {h k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (r:TerminalCase H h k)
variable [Nonempty r.a.z.2.key.Cells]
local notation "a" => r.a
local notation "p" => r.p
local notation "s" => r.scr
local notation "C" => (a).w.toCode p s (a).o List.mem_finRange
local notation "OP" => (a).originalPage p s
local notation "PG" => (a).expectedPage H s p
local notation "D" => ((OP).img.ordinals (OP).keys).1
local notation "M" => 4096*(C).j
local notation "A" => cutBound (C).N (Fintype.card (C).X)
local notation "cart" => (a).publishedCart p s M
local notation "dev" => (a).publishedReport p s
local notation "SB" => (slotBook (D).xs (D).es (C).l M (OP).img.width).1
local notation "ARR" => (measuredFinish (verifierBooks p) (D).xs (D).es (OP).img.width (OP).img.rulers (OP).img.sockets (OP).origin).1
local notation "sh" b => codeSheet C (PG).img.points ((PG).img.ordinals (PG).keys).1.es.data (List.ofFn b)

theorem submitted_terminal_bill (bits:Word) (len:bits.length≤(a).n^2) (b:CoinField (C).words)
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
    (pageTerminal OP D rep (cart).eq (dev).edge ARR rows (cart).root ordinalTest ((cart).tag M) SB
       ((a).submittedDraw p s b) ((a).submittedGrid p s) bits).2≤r.bill.cost := by
  let P:Paint (D).xs.Id (C).l M:=fun j i x=>(ordinalPaint (D).xs (OP).img.width rows (cart).root ordinalTest ((cart).tag M) j i x).1
  let Y:(D).es.Id→Finset (D).xs.Id:=fun e=>Finset.univ.filter (fun x=>((OP).img.ordinalForbidden D e x).1=true)
  let σ:=Carrier.grid (D).xs.equiv.symm (D).es.equiv.symm ((a).expectedLottery p s b).2.2
  have L:=(a).actual_lookup_fees p s
  have S:=(a).terminal_static_scalars p s
  have lay:=(a).terminal_layout_fees p s
  have hs:=(a).terminal_header_span p s
  have comp:=(a).terminal_components
  have WW:64≤r.W:=by dsimp only [W];omega
  have TT:1≤r.T:=by dsimp only [T];omega
  have ws:(a).terminalSize+1≤r.W:=Nat.le_add_right ..
  have wd:(a).terminalDynW≤r.W:=Nat.le_add_left ..
  have td:(a).terminalDynT≤r.T:=by dsimp only [T];omega
  have ts:normalizedCap (a).terminalSize≤r.T:=by dsimp only [T,PriceCase.terminalTime];omega
  have tl:Snapshot.fieldFee (a).lookupSize≤r.T:=by dsimp only [T,PriceCase.terminalTime];omega
  have growW:(C).w+1≤r.W:=((a).terminal_grid_width p s).trans ws
  have tstatic:(a).terminalTime≤r.T:=by dsimp only [T];omega
  have mg:M+2≤r.W:=hs.2.2.2.1.trans (by omega)
  have ch:frozenCellBill (Fintype.card (a).z.2.key.Nodes) (Fintype.card (a).z.2.key.Cells)
      (Fintype.card (a).z.2.key.Cells+1)≤r.T:=
    (hostCharge_le (a).z.2.key).trans (comp.2.2.2.2.2.2.1.trans (by dsimp only [T,PriceCase.terminalTime];omega))
  have cm:intTapeBill M 1≤r.T:=by
    have x:M≤(a).terminalSize:=(Nat.le_add_right M 2).trans hs.2.2.2.1
    have c:intTapeBill M 1≤fixedInt (a).terminalSize:=PriceCase.intBillMono (r:=1) (v:=1) x le_rfl
    exact c.trans (by dsimp only [T,PriceCase.terminalTime];omega)
  have gl:((a).submittedGrid p s).1.length=(C).w+1:=
    (congrArg List.length (cloneWord_val _).1).trans ((a).expectedRegisters p s r.placed).gridLength
  have gc:((a).submittedGrid p s).2≤r.T:=by
    unfold PriceCase.submittedGrid
    rw [(cloneWord_val _).2,((a).expectedRegisters p s r.placed).gridLength]
    have cc:(C).w+1≤(a).terminalSize+1:=(a).terminal_grid_width p s
    dsimp only [T];omega
  change _ ≤ (@pageBill h (a).n V E H (a).z s OP D M (verifierBooks p).gaps.data.length
    (verifierBooks p).verts.data.length (verifierBooks p).fresh.data.length SB r.W r.T (a).lookupSize
    (Snapshot.fieldFee (a).lookupSize) (a).expandedBudget (terminalRangeBill (a).terminalSize) (fixBill (a).terminalSize)).cost
  refine @pageTerminal_bill h (a).n V E ‹Fintype V› ‹Fintype E› H (a).z s OP D rep (cart).eq (dev).edge
    M (verifierBooks p).gaps.data.length (verifierBooks p).verts.data.length (verifierBooks p).fresh.data.length
    ARR rows (cart).root ordinalTest ((cart).tag M) SB
    ((a).submittedDraw p s b) ((a).submittedGrid p s) bits len (2^(C).w) P Y σ r.W r.T (a).lookupSize (Snapshot.fieldFee (a).lookupSize)
    (a).expandedBudget (terminalRangeBill (a).terminalSize) (fixBill (a).terminalSize) WW TT ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · intro j i x; rfl
  · intro e x; simp [Y]
  · exact (a).submittedGrid_value p s r.placed
  · exact (a).submittedDraw_value p s b
  · exact bound_weaken d0.1 wd td
  · exact bound_weaken d0.2.1 wd td
  · intro e; exact bound_weaken (d0.2.2.1 e) wd td
  · intro e x; exact bound_weaken (d0.2.2.2.1 e x) wd td
  · intro x y; exact bound_weaken (d0.2.2.2.2.1 x y) wd td
  · intro i; exact bound_weaken ((S).1 i) ws ts
  · exact bound_weaken (S).2.1 ws ts
  · intro j; exact ((d0.2.2.2.2.2.2 j).1).trans (by omega)
  · exact gl.le.trans growW
  · intro j i x; exact (d0.2.2.2.2.2.1 j i x).trans td
  · intro e x; exact (L.forbid e x).trans tl
  · intro j; exact ((d0.2.2.2.2.2.2 j).2).trans td
  · exact gc
  · intro x; exact (L.aux x).trans tl
  · intro e x; exact (L.port e x).trans tl
  · intro x; exact (L.tag x).trans tl
  · intro i x; exact (L.point i x).trans tl
  · intro i; exact (L.active i).trans tl
  · intro i; exact (L.anchor i).trans tl
  · exact ch
  · exact bound_weaken (S).2.2.1 ws ts
  · exact bound_weaken (S).2.2.2.1 ws ts
  · exact bound_weaken (S).2.2.2.2 ws ts
  · exact mg
  · exact cm
  · intro i; exact bound_weaken ((a).terminal_header_words p s i) ws tstatic
  · exact lay.1
  · exact lay.2.1
  · exact lay.2.2.1
  · exact L.dist
  · exact L.distFee

#print axioms submitted_terminal_bill
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.TerminalCase
