import KiwiLean.R412.SearchStaticObserverCharge
/-! Scalar projections of the simultaneous port allowance, established
before instantiation at the concrete graph forest. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
structure PortLimits (h n d:ℕ) : Prop where
  width:d≤sourceObsCap h n d
  vertices:n+4*h≤sourceObsCap h n d
  pairs:(n+4*h)^2≤sourceObsCap h n d
  step:highD h n≤sourceObsCap h n d
  range:rangeBill h n≤sourceObsCap h n d
  labels:nameBound (nameBound d 40) 8≤sourceObsCap h n d
  routes:Shape.localShelf h≤sourceObsCap h n d
  adjacency:edgeToll (n+4*h)≤sourceObsCap h n d
  tags:3*(n+4*h)+3≤sourceObsCap h n d
  rails:localFee h n+5≤sourceObsCap h n d
  trees:(3*((n+4*h)^2)+1)*(d+2)+2≤sourceObsCap h n d
theorem all_port_limits (h n d:ℕ) : PortLimits h n d := by
  constructor <;> dsimp only [sourceObsCap] <;> omega
#print axioms all_port_limits
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
