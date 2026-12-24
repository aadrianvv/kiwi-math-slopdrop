import KiwiLean.R412.SearchTapeOriginalRunRolled
import KiwiLean.R412.SearchMetadataOriginalTryView
import KiwiLean.R412.SearchMetadataRawSubmitLaw
/-! Composition at one *actual* emitted row, on one flat Boolean input.
No LP point, trajectory, random-vs-global success assertion or price
inequality is a premise. The sole terminal boundary is the native
physical publisher on the stored report for the same trajectory. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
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
local notation "viewDisk" => fun z:DiskFrame×Fraction=>(z.1.interpret a.n,z.2.read)

attribute [local irreducible] Fintype.card PageMeta.tryPositive PageMeta.storedSubmit CodeView offerView
  rollCode expectedLottery namedAttempt codeSheet Snapshot.ordinals Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing

theorem expected_control (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words):
    a.RawSubmitLaw p scr placed bits b:=by
  intro raw actual cap rwid nz fits terminal
  let R:=a.originalTryView p scr placed bits (List.ofFn b) raw
  let Q:=a.original_attempt_rolled p scr placed bits b raw actual cap rwid nz fits terminal
  exact R.trans Q
#print axioms expected_control
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
