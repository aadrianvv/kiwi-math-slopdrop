import KiwiLean.R412.SearchStaticNameGrowth
import KiwiLean.R412.SearchStaticNameCache
import KiwiLean.R412.SearchMetadataHostObservers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
def rangeBill (h n:ℕ) :=
  let v:=highLevel h;let s:=10^6*h^2
  (1+highD h n*(2*(100*extent h)+4))+
    ((1+(4*n)*(2*v+4))+(1+(v*(4*n))*(2*s+4))+4)+4
def sourceObsCap (h n d:ℕ) :=
  let M:=n+4*h
  d+M+M^2+highD h n+rangeBill h n+nameBound (nameBound d 40) 8+shelfAxes h+Shape.localShelf h+
  edgeToll M+(3*M+3)+(localFee h n+5)+((3*(M^2)+1)*(d+2)+2)+4
#print axioms sourceObsCap
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
