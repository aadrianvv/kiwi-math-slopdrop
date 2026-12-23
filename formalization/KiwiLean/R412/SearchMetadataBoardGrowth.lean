import KiwiLean.R412.SearchMetadataBoardFee
import KiwiLean.R412.SearchStaticTollAlgebra
/-! Genuine ordinary-polynomial closure of the route bills, including the
common-route maximum over a variable number of signed directions. Inputs
are independently metered dynamic callback widths/work and static shelves. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork StaticMeter
variable {A:Type} {s:A→ℕ}
theorem arithmetic_growth (l w c:A→ℕ) (L:VisitGrowth s l) (W:VisitGrowth s w) (C:VisitGrowth s c) :
    VisitGrowth s (fun a=>boardWidth (l a) (w a)) ∧ VisitGrowth s (fun a=>partFee (l a) (w a) (c a)) ∧
    VisitGrowth s (fun a=>testBill (l a) (w a) (c a)) := by
  have P:VisitGrowth s (fun a=>sumCap (l a) (w a)):=by dsimp only [sumCap];meter_poly
  have Q:VisitGrowth s (fun a=>sumBill (l a) (w a) (c a)):=by dsimp only [sumBill,qUnit];meter_poly
  refine ⟨?_,?_,?_⟩
  · dsimp only [boardWidth,priceWidth];meter_poly
  · dsimp only [partFee,divideBill,quotCap,invBill,qUnit];meter_poly
  · dsimp only [testBill,cmpCap,qUnit];meter_poly
theorem board_cost_polynomial (n l k w c:A→ℕ) (N:VisitGrowth s n) (L:VisitGrowth s l)
    (K:VisitGrowth s k) (W:VisitGrowth s w) (C:VisitGrowth s c) :
    VisitGrowth s (fun a=>k a+routeFee (l a) (w a) (c a)+3) ∧
    VisitGrowth s (fun a=>blockBill (n a) (l a) (k a) (w a) (c a)) ∧
    VisitGrowth s (fun a=>jointBill (n a) (l a) (k a) (w a) (c a)) := by
  obtain ⟨p,q,r⟩:=arithmetic_growth l w c L W C
  have t:VisitGrowth s (fun a=>cmpCap (boardWidth (l a) (w a))):=by dsimp only [cmpCap,qUnit];meter_poly
  have z:VisitGrowth s (fun a=>vectorFee (n a) (l a) (w a) (c a)):=by dsimp only [vectorFee,extentCap];meter_poly
  refine ⟨?_,?_,?_⟩
  · dsimp only [routeFee,extentCap];meter_poly
  · dsimp only [blockBill];meter_poly
  · dsimp only [jointBill,extentCap];meter_poly
#print axioms arithmetic_growth
#print axioms board_cost_polynomial
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
