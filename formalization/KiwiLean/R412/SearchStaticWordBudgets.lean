import KiwiLean.R412.SearchStaticEmittedFee
import KiwiLean.R412.SearchStaticCompletePrep
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
attribute [local irreducible] matrixOnRecord prepOnRecord
private theorem paid {A:Type} (v:A×ℕ) (prep:ℕ) : (billPayload v prep).2=2*prep+v.2+16 := rfl
private theorem charged (a:PriceCase h k) : a.charge.2=2*a.prepTally+a.emittedTable.2+16 :=
  paid a.emittedTable a.prepTally
theorem all_word_work : Grow (fun a:PriceCase h k=>a.charge.2) := by
  have B:Grow (fun a:PriceCase h k=>2*a.prepTally+a.emittedTable.2+16):=
    (2*growthOf growPrepTally+growthOf growEmittedFee+16).bound
  exact B.mono (fun a=>a.charged.le)
#print axioms all_word_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
