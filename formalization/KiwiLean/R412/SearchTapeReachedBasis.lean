import KiwiLean.R412.SearchTapeReachedDimensions
import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchTapePhysicalNamesBase
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchStaticCodeRows
import KiwiLean.R412.SearchStaticOriginalWords
import KiwiLean.R412.SearchStaticStoredQuality
/-! Dimension identities for physical per-page charge. Source length,
edge count, names, window width and output bits are not cost or success
premises: all equality follows from the static source and the actual
unstructured bit word. -/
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

omit [Fintype V] [Fintype E] in
theorem trueSignedLines:
    linesView a.charge.1=namedView (C).problem (C).order ∧
    ∀v∈a.charge.1,v.cells.length≤a.w.numCols ∧ v.Fits a.rowW :=by
  exact ⟨a.actual_words.trans (a.w.codeWords p s a.o List.mem_finRange).symm,
    fun v hv=>⟨(a.storedQuality.2 v hv).1.le,(a.storedQuality.2 v hv).2.1⟩⟩
#print axioms trueSignedLines
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
