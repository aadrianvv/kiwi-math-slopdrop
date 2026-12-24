import KiwiLean.R412.SearchMetadataActualReceipt
import KiwiLean.R412.SearchTapePageLawTypes
/-! The terminal receipt of every populated record, with its own geometry and real bit sheet. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem suppliedReceipts (H:Diagram V E) (h:ℕ):AllReceipts H h:=by
  intro a p sc inst placed bits _graph b
  exact a.actualTerminalReceipt p sc placed bits b
#print axioms suppliedReceipts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
