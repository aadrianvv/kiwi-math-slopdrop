import KiwiLean.R412.SearchMetadataCaseLawTypes
import KiwiLean.R412.SearchMetadataCountedCases
import KiwiLean.R412.SearchMetadataSubmittedControl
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
  intro a p sc inst hp word graph
  let C:=a.w.toCode p sc a.o List.mem_finRange
  have K:=fun u:CoinField C.words=>a.submitted_control p sc hp word u (all a p sc hp word graph u)
  exact a.original_counted_claims p sc hp word K
#print axioms caseLaws_of_receipts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
