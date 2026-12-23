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
/- Reads of the actual incoming tape words, with the original code instance. -/
set_option linter.defProp false in
def originWords (b:CoinField (C).words) :=
  let E (i j:X):((cart).eq i j).1=true↔i=j:=((P).img.pointWire_spec (P).keys i j).1
  let D (i j:EE):((dev).edge i j).1=true↔i=j:=((books).es.sameKey_spec (P).img.width i j).1
  codeSheet_words C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (listing_size _ (P).keys.points.2 (P).keys.points.1) (listing_size _ (books).es.total (books).es.unique)
    (cart).eq (dev).edge E D b

#print axioms originWords
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
