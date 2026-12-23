import KiwiLean.R412.SearchStaticSweepMath
import KiwiLean.R412.SearchMetadataHeaderBinding
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
def PriceCase.sweepSource (a:PriceCase h k):SweepSource:=sweepHead a.m (Fintype.card a.z.2.key.Cells) a.w.numCols a.preflightHead.1
#print axioms PriceCase.sweepSource
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
