import KiwiLean.R412.SearchMetadataCaseFromLaunch
import KiwiLean.R412.SearchTapeExpectedControl
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem caseLaws_of_receipts (all:AllReceipts H h):CaseLaws H h:=by
  apply caseLaws_from_raw_launch all
  intro a p sc inst hp word u
  exact a.expected_control p sc hp word u
#print axioms caseLaws_of_receipts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
