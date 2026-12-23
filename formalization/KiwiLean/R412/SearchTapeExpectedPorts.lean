import KiwiLean.R412.SearchTapeExpectedWords
import KiwiLean.R412.SearchTapeReachedSheet
import KiwiLean.R412.SearchMetadataProofApplication
import KiwiLean.R412.SearchTapePhysicalPostGame

/-! Every cap here is proved for the actually retained point and
stage on the same flat coin record, even on a false host guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound N (@Fintype.card X (C).xFin)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.PreparedRow.renderMenu Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b
local notation "rows" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
/- All clock table entries and true report values at this reached raw
point, on this same unstructured flat word. -/
set_option linter.defProp false in
def originPorts (b:CoinField (C).words) (raw:List RawLine) (actual:linesView raw=namedView rows visits)
    (cap rwid:ℕ)(nz:1≤rwid)(fits:∀v∈raw,v.cells.length≤cap ∧ v.Fits rwid)
    (q:ActiveRecord (TapeStage X M) m) (live:((cart).attempt (C).positive a.w.rawWidth A raw (sh b)).1=some (some q)) :=
  let u:=a.expectedLottery p s b
  let wr:=a.originWords p s b
  let ga:=a.physical_gate_cost p s raw actual cap rwid nz fits (sh b) u.1 wr.1 wr.2.1
  let fields:=a.publishedCart_rows p s M q.1 ((ga.2 q live).1)
  let reached:=fun (st:TapeStage X M) (e:q.2=some st)=>(a.reached_report p s raw actual cap rwid nz fits (sh b) u.1 wr.1 wr.2.1 q live st e).1
  And.intro fields reached
#print axioms originPorts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
