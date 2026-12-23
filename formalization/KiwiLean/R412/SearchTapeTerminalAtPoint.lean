import KiwiLean.R412.SearchTapeExpectedReceipt
/-! Express the original terminal predicate at any original shift. All nonrandom fields, reports and printed names stay on this very page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
local notation "pack" => (C).namedBox (a.resultVertices p scr) (a.resultPieces p)
def physicalTerminalAt (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words) (u:(C).Tape):Prop:=
  let send:=a.senderForCode p scr placed bits (List.ofFn b)
  ∀(y:Point (C).m)(st:Stage X M)(q:ReportStore X (C).E),
    let r:=(C).chart.report (C).scales (C).l ⟨y,some st,0⟩ st
    q.Reads (cart).eq (dev).edge r→∀(rows:List (Fin ((C).l+4)×SplitRows X M)),
    offerView a.n (send q rows).1=mapPublic pack
      ((C).print.finalAnswer (C).chart (C).scales (C).aux (C).diagram (C).vertex (ForestMeter.flatAdj bits) (C).includeV
        (some r) (some (fun j i x=>(paintCell rows (cart).root ordinalTest ((cart).tag M) j i x).1)) u.2.2)

attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.rawTables Shape.PreparedRow.listing
  Snapshot.ordinals publishedCart publishedReport senderForCode Fintype.card expectedLottery
theorem physicalTerminal_origin (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (terminal:a.TerminalReceipt p scr placed bits b):
    a.physicalTerminalAt p scr placed bits b (a.expectedLottery p scr b):=terminal
#print axioms physicalTerminal_origin
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
