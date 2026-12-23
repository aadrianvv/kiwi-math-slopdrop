import KiwiLean.R412.SearchTapeCodeFunding
import KiwiLean.R412.SearchTapeDrawFees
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
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "m" => a.w.numCols
local notation "Nn" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound Nn (@Fintype.card X (C).xFin)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b

attribute [local irreducible] publishedCart publishedReport
theorem fundedRawPage (b:CoinField (C).words):
    codeFunding C cart dev (P).img.points (books).es.data (List.ofFn b) raw
      a.chargedGate a.saveFee a.savedPaintFee:=by
  refine ⟨a.trueGateFee p s b,?_⟩
  intro q live st saved
  have report:=a.reachedFees p s b q live st saved
  have draw:=a.reachedPaint p s b q live st saved
  exact ⟨report.1,draw.1⟩
#print axioms fundedRawPage
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
