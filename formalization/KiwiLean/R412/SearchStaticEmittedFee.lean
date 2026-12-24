import KiwiLean.R412.SearchStaticScalarCharges
import KiwiLean.R412.SearchStaticFilledAllowance
import KiwiLean.R412.SearchStaticWirePrice
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
def emittedTable (a:PriceCase h k) :=
  matrixOnRecord a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits
theorem emittedContents (a:PriceCase h k) : a.emittedTable.1=a.numericOutput.1 := by
  change (a.w.fillWords a.q a.d a.cache a.col a.visits a.p).1=(a.w.filledRaw a.q a.d a.cache a.col a.visits a.p).1
  exact a.w.fillWords_contents a.q a.d a.cache a.col a.visits a.p
theorem growEmittedFee : Grow (fun a:PriceCase h k=>a.emittedTable.2) := by
  have E:Grow (fun a:PriceCase h k=>a.cache.edges.1.length):=growGround.2.2.1.mono (fun _=>Nat.le_add_right ..)
  have C:Grow (fun a:PriceCase h k=>a.col.seq.1.length):=growNames.1.mono (fun _=>Nat.le_add_right ..)
  have U:=copyQuote_grows E (@growD h k) C (@growAllowance h k)
  apply U.mono;intro a
  change (a.w.fillWords a.q a.d a.cache a.col a.visits a.p).2≤_
  exact a.w.fillWords_priced a.q a.d a.cache a.col a.visits a.p a.caps a.wireAllowance a.wire_priced.1
#print axioms emittedContents
#print axioms growEmittedFee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
