import KiwiLean.R412.SearchTapeOriginalSender
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapeOutputViews
import KiwiLean.R412.SearchTapeNamedValid
import KiwiLean.R412.SearchTapePaintPages
import KiwiLean.R412.SearchMetadataSlotRank
import KiwiLean.R412.SearchTerminalFinalAnswer

/-! The exact promised value at the physical terminal, independent of how its live input was obtained. -/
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
def resultVertices:=(books).xs.equiv.symm.sumCongr (verifierBooks p).fresh.equiv.symm
def resultPieces:=(verifierBooks p).gaps.equiv.symm
local notation "pack" => (C).namedBox (a.resultVertices p scr) (a.resultPieces p)
local notation "viewDisk" => fun z:DiskFrame×Fraction=>(z.1.interpret a.n,z.2.read)

/-- This is the narrow terminal interface: the stored shift obtained from
the same flat word is used on the computed paint rows and true report.
Every returned finite proposal is interpreted, not just its score. -/
def TerminalReceipt (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words):Prop:=
  let u:=a.expectedLottery p scr b
  let send:=a.senderForCode p scr placed bits (List.ofFn b)
  ∀(y:Point (C).m)(st:Stage X M)(q:ReportStore X (C).E),
    let r:=(C).chart.report (C).scales (C).l ⟨y,some st,0⟩ st
    q.Reads (cart).eq (dev).edge r→∀(rows:List (Fin ((C).l+4)×SplitRows X M)),
    offerView a.n (send q rows).1=mapPublic pack
      ((C).print.finalAnswer (C).chart (C).scales (C).aux (C).diagram (C).vertex (ForestMeter.flatAdj bits) (C).includeV
        (some r) (some (fun j i x=>(paintCell rows (cart).root ordinalTest ((cart).tag M) j i x).1)) u.2.2)

#print axioms TerminalReceipt
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
