import KiwiLean.R412.SearchMetadataSparseCost
import KiwiLean.R412.SearchStaticTollAlgebra
/-! Uniform fixed-host polynomial clocks for before, tied, pair, support,
and the forbidden mask observer. In particular no exponent depends on a
candidate's return value, graph, LP point or random bit tape. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Shape
variable {A:Type} {s:A→ℕ}
theorem sparse_query_growth (d k w c u v:A→ℕ) (es ns rays:ℕ)
    (D:VisitGrowth s d) (K:VisitGrowth s k) (W:VisitGrowth s w)
    (C:VisitGrowth s c) (U:VisitGrowth s u) (V:VisitGrowth s v) :
    VisitGrowth s (fun a=>strictBill (d a) (w a) (c a)+2*k a+5) ∧
    VisitGrowth s (fun a=>v a+u a+u a+4*k a+7) ∧
    VisitGrowth s (fun a=>ns*(rigidBill es (d a) (k a) (w a) (c a) (u a)+
      rigidBill es (d a) (k a) (w a) (c a) (u a)+3+3)+2) ∧
    VisitGrowth s (fun a=>u a+(u a+2*k a+5)+(rays*((farBill (d a) (w a) (c a)+2*k a+5)+3)+2)+6) := by
  have P:VisitGrowth s (fun a=>strictBill (d a) (w a) (c a)):=by dsimp only [strictBill];meter_poly
  have Q:VisitGrowth s (fun a=>rigidBill es (d a) (k a) (w a) (c a) (u a)):=by dsimp only [rigidBill];meter_poly
  have R:VisitGrowth s (fun a=>farBill (d a) (w a) (c a)):=by dsimp only [farBill];meter_poly
  exact ⟨by meter_poly,by meter_poly,by meter_poly,by meter_poly⟩
#print axioms sparse_query_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
