import KiwiLean.R412.SearchTapeExpectedAttempt
import KiwiLean.R412.SearchTapePhysicalPostGame
import KiwiLean.R412.SearchTapePageControl
import KiwiLean.R412.SearchTapePagePrize

/-! Composition at one *actual* emitted row, on one flat Boolean input.
No LP point, trajectory, random-vs-global success assertion or price
inequality is a premise. The sole terminal boundary is the native
physical publisher on the stored report for the same trajectory. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*C.j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => (P.img.ordinals P.keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
def resultVertices:=books.xs.equiv.symm.sumCongr (verifierBooks p).fresh.equiv.symm
def resultPieces:=(verifierBooks p).gaps.equiv.symm
local notation "pack" => C.namedBox (a.resultVertices p scr) (a.resultPieces p)
local notation "viewDisk" => fun z:DiskFrame×Fraction=>(z.1.interpret a.n,z.2.read)

/-- This is the narrow terminal interface: the stored shift obtained from
the same flat word is used on the computed paint rows and true report.
Every returned finite proposal is interpreted, not just its score. -/
def TerminalReceipt (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField C.words):Prop:=
  let u:=a.expectedLottery p scr b
  let send:=a.senderForCode p scr placed bits (List.ofFn b)
  ∀(y:Point C.m)(st:Stage X M)(q:ReportStore X C.E),
    let r:=C.chart.report C.scales C.l ⟨y,some st,0⟩ st
    q.Reads cart.eq dev.edge r→∀(rows:List (Fin (C.l+4)×SplitRows X M)),
    offerView a.n (send q rows).1=mapPublic pack
      (C.print.finalAnswer C.chart C.scales C.aux C.diagram C.vertex (ForestMeter.flatAdj bits) C.includeV
        (some r) (some (fun j i x=>(paintCell rows cart.root ordinalTest (cart.tag M) j i x).1)) u.2.2)

theorem expected_control (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField C.words)
    (raw:List RawLine) (actual:linesView raw=namedView C.problem C.order)
    (cap rwid:ℕ)(nz:1≤rwid)(fits:∀v∈raw,v.cells.length≤cap ∧ v.Fits rwid)
    (terminal:a.TerminalReceipt p scr placed bits b):
    offerView a.n (P.tryPositive raw (List.ofFn b) (P.storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (ForestMeter.flatAdj bits) (a.expectedLottery p scr b):=by
  let sh:=codeSheet C P.img.points books.es.data (List.ofFn b)
  let u:=a.expectedLottery p scr b
  let send:=a.senderForCode p scr placed bits (List.ofFn b)
  let endDec:=fun z:DiskFrame×Fraction=>(z.1.interpret a.n,z.2.read)
  let lp:=cart.attempt C.positive C.bits (cutBound C.N (Fintype.card X)) raw sh
  have E:=(P.img.pointWire_spec P.keys)
  have L (x y:X):(cart.eq x y).1=true↔x=y:=(E x y).1
  have D (x y:C.E):(dev.edge x y).1=true↔x=y:=(books.es.sameKey_spec P.img.width x y).1
  obtain ⟨first,fresh,paint,_⟩:=codeSheet_words C P.img.points books.es.data P.keys.points.2 books.es.total
    (listing_size _ P.keys.points.2 P.keys.points.1) (listing_size _ books.es.total books.es.unique) cart.eq dev.edge L D b
  have h:=a.true_system p scr
  have post (q:ActiveRecord (TapeStage X M) C.m) (live:lp.1=some (some q)):=by
    let rr:=a.physical_gate_cost p scr raw actual cap rwid nz fits sh u first fresh
    let aux:=a.publishedCart_rows p scr M q.1 ((rr.2 q live).1)
    let receipts:=fun st e=>(a.reached_report p scr raw actual cap rwid nz fits sh u first fresh q live st e).1
    exact post_page_reads C.print C.chart C.scales C.aux C.diagram C.vertex (ForestMeter.flatAdj bits) C.includeV
      cart dev C.positive ordinalTest ordinalTest_true u.2.1 u.2.2 (fun j l i x=>sh.paintWord cart.eq (j,l,i,x)) paint
      q aux send endDec pack receipts rfl (fun st e rs _=>terminal q.1.point (st.mean C.positive cart.eq (cart.tag M))
        (dev.reportSheet M C.l q.1 st).1 (receipts st e) rs)
  have K:=page_program_original C.print C.chart C.scales C.aux C.diagram C.vertex (ForestMeter.flatAdj bits) C.includeV
    cart dev C.positive (a.publishedCart_topology p scr M) C.problem C.order h.2.2.1 C.bits h.1 h.2.1
    raw actual sh u first fresh send endDec pack post
  rw [a.try_expected_eq p scr placed bits (List.ofFn b) raw]
  exact K
#print axioms expected_control
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
