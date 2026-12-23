import KiwiLean.R412.SearchMetadataFreezeGrowth
import KiwiLean.R412.SearchMetadataNumericFits
import KiwiLean.R412.SearchMetadataRailFees
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k)
def keyedToll:=1+a.col.seq.1.length*(a.d+4)+3
def rootToll:=(3*shelfAxes h+1)*(a.d+1)+5
def memberToll:=((3*(a.cache.labels.1.length*a.m)+1)*(a.d+1)+3)+((3*(a.cache.edges.1.length*a.m)+1)*(a.d+1)+3)+3
def faceToll:=a.keyedToll+a.markBudget+a.rootToll+a.memberToll+a.scalarBudget+1
theorem growFaceToll : Grow (fun a:PriceCase h k=>a.faceToll) := by
  let d:=growthOf (@growD h k);let m:=growthOf (@growM h k)
  let c:=growthOf ((@growNames h k).1.mono (show ∀a:PriceCase h k,a.col.seq.1.length≤nameLoad a.col.seq from fun _=>Nat.le_add_right ..))
  let l:=growthOf ((@growGround h k).2.1.mono (show ∀a:PriceCase h k,a.cache.labels.1.length≤nameLoad a.cache.labels from fun _=>Nat.le_add_right ..))
  let e:=growthOf ((@growGround h k).2.2.1.mono (show ∀a:PriceCase h k,a.cache.edges.1.length≤nameLoad a.cache.edges from fun _=>Nat.le_add_right ..))
  let one:=Growing.constant (s:=srcSize h k) 1
  let col:=one+c*(d+4)+3;let r:=Growing.constant (s:=srcSize h k) (3*shelfAxes h+1)*(d+1)+5
  let f:=((3*(l*m)+1)*(d+1)+3)+((3*(e*m)+1)*(d+1)+3)+3
  exact (col+growthOf (@growsRails h k).2.2+r+f+growthOf (@growScalarBudget h k)+1).bound
#print axioms growFaceToll
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
