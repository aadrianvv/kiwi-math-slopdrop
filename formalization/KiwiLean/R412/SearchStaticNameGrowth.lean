import KiwiLean.R412.SearchStaticValidationCore
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
theorem localFee_growth (h:ℕ) : VisitGrowth id (localFee h) := by
  let c:=fun a:ℕ=>Growing.constant (s:=(id:ℕ→ℕ)) a
  let n:=Growing.source (id:ℕ→ℕ);let m:=n+c (4*h);let e:=4*m^2+5*m+12;let d:=c (10^6*h^2)*(c (highLevel h)*(4*n))
  let p:=4*(m+2)^6
  let halo':=p+m*(m*(m+m^2+4)+m+2)+p*(2*m+3)
  let div:=(1+32*(2*d+4))+(2*(32*d)+4+m*(4*(32*d)+8)+2)+3
  let walk:=1+m*(((e+2*m+4)+2*(m^2)+5)+4)+5
  let travel:=1+m*walk+((1+32*(2*d+4))+(1+(32*d)*(2*(m+1)+4))+5)+div+2*(2*(m+1)+1)+9
  let span:=(m+1)+d+c (1000000*extent h)+2*m+(3*(m^2+2*m+6)+(2*m+1)+6)+travel+(e+2*(3*m+3)+6)
  let build:=m*((3*m+3+5)+m+3)+2*(halo'+4*(m+2)^6+m^2+8)*(e+1)+5
  let k:=3000*(span+1)
  let checks:=8*(span+1)^2+(9*span+21)+(2*k+3)+2*(span*(2*k+5)+1)+(span*(k+2)+2)+
    (span*(span*(2*span+5)+3)+1+(span*(span+4)+1)+3)+30
  exact ((build+m^2+div+8)+checks+3).bound
#print axioms localFee_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
