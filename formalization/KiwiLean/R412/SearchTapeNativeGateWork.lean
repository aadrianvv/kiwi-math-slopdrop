import KiwiLean.R412.SearchTapeExpectedWords
/-! Every cap here is proved for the actually retained point and
stage on the same flat coin record, even on a false host guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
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

local notation "raw" => a.charge.1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b

/- The original measured gate with the signed dense table and its own clock-word list. -/
set_option linter.defProp false in
def nativeGateWork (b:CoinField (C).words) :=
  let v:=a.trueSignedLines p s
  let wr:=a.originWords p s b
  (a.physical_gate_cost p s raw v.1 a.w.numCols a.rowW (Nat.le_add_right ..) v.2
    (sh b) (a.expectedLottery p s b).1 wr.1 wr.2.1).1
#print axioms nativeGateWork
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
