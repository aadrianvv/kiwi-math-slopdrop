import KiwiLean.R412.SearchTapeOriginalLPBack
import KiwiLean.R412.SearchTapeExpectedOriginal
import KiwiLean.R412.SearchMetadataOriginalRoll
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

local notation "rowSys" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o
  (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
local notation "MN" => a.w.renderMenu scr
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawTables Shape.PreparedRow.renderMenu Shape.PreparedRow.listing

attribute [local irreducible] Fintype.card codeSheet Snapshot.ordinals cutBound outer

attribute [local irreducible] CodeView offerView rollCode expectedLottery namedAttempt
set_option linter.defProp false in
def original_attempt_rolled (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (raw:List RawLine) (actual:linesView raw=namedView (C).problem (C).order)
    (cap rwid:ℕ)(nz:1≤rwid)(fits:∀v∈raw,v.cells.length≤cap ∧ v.Fits rwid)
    (terminal:a.TerminalReceipt p scr placed bits b) :=
  let src:=a.originalSourceLPView p scr raw actual
  let Q:=a.original_attempt_control p scr placed bits b raw src cap rwid nz fits terminal
  let roll:=a.originalRollCodeView p scr bits b
  Q.trans roll
#print axioms original_attempt_rolled
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
