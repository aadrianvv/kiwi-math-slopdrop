import KiwiLean.R412.SearchMetadataCaseLawTypes
import KiwiLean.R412.SearchMetadataCountedCases
import KiwiLean.R412.SearchMetadataRawSubmitLaw
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
/-- Production of all three page laws from the complete same-sheet physical run.
The page law consumes its actual terminal receipt and both signed LP bit bounds. -/
theorem caseLaws_from_raw_launch (all:AllReceipts H h)
    (launch:∀(a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(sc:a.z.2.key.Script)
      [Nonempty a.z.2.key.Cells](hp:placementBook H a.z.2.key=some p)(word:Word)
      (u:CoinField (a.w.toCode p sc a.o List.mem_finRange).words),a.RawSubmitLaw p sc hp word u):
    CaseLaws H h:=by
  intro a p sc inst hp word graph
  let C:=a.w.toCode p sc a.o List.mem_finRange
  have K:=fun u:CoinField C.words=>a.submitted_from_raw_law p sc hp word u (all a p sc hp word graph u) (launch a p sc hp word u)
  exact a.original_counted_claims p sc hp word K
#print axioms caseLaws_from_raw_launch
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
