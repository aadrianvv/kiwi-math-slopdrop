import KiwiLean.R412.SearchTapeSenderProject
import KiwiLean.R412.SearchMetadataSubmittedDraw
/-! Inventory of the actual terminal invocation: all six setup reads,
full original pageTerminal and its binary output, on one real sheet. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "OP" => a.originalPage p s
local notation "d" => ((OP).img.ordinals (OP).keys).1
local notation "slot" => slotBook (d).xs (d).es (C).l M (OP).img.width
local notation "arr" => measuredFinish (verifierBooks p) (d).xs (d).es (OP).img.width (OP).img.rulers (OP).img.sockets (OP).origin
local notation "grid" => a.submittedGrid p s
def submittedWork (bits:Word) (b:CoinField (C).words) (q:ReportStore (C).X (C).E) (rows:List (Fin ((C).l+4)×SplitRows (C).X M)):=
  let z:=pageTerminal OP d q (cart).eq (dev).edge (arr).1 rows (cart).root ordinalTest ((cart).tag M) (slot).1
    (a.submittedDraw p s b) grid bits
  (z.1,(readSupplyRegisters OP).2+((OP).img.ordinals (OP).keys).2+
    (verifierAt H a.z.2.key (OP).img.width).2+(arr).2+(slot).2+(grid).2+z.2+12)
theorem senderForCode_present (placed:placementBook H a.z.2.key=some p)
    (bits:Word)(b:CoinField (C).words)(q:ReportStore (C).X (C).E)(rows:List (Fin ((C).l+4)×SplitRows (C).X M)):
    (a.senderForCode p s placed bits (List.ofFn b)) q rows=a.submittedWork p s bits b q rows:=by
  rw [a.senderForCode_pair_eq p s placed bits b q rows]
  have eg:cloneWord (OP).regs.gridAlphabet=grid:=congrArg (fun (t:PageMeta H a.z s)=>cloneWord t.regs.gridAlphabet) (a.expected_original p s).symm
  unfold PageMeta.senderSheet;dsimp only
  rw [verifierAt_present H _ _ p placed]
  dsimp only [submittedWork,freezeVerifier];rw [show cloneWord (readSupplyRegisters OP).1.2.gridAlphabet=grid from eg]
  rfl
#print axioms senderForCode_present
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
