import KiwiLean.R412.SearchStaticObserverCharge
import KiwiLean.R412.SearchStaticObserverBudget
import KiwiLean.R412.SearchStaticPayloadBank
import KiwiLean.R412.SearchStaticSparseKernel
import KiwiLean.R412.SearchStaticTollAlgebra
/-! Ordinary polynomial closure for the fully specified preparation and
rendering fee expressions. All finite-chart shelf constants depend only on
the fixed host. No source-specific hidden exponent occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter Spread
variable {A:Type} {s:A→ℕ}
theorem sourceObs_growth (h:ℕ) (n d:A→ℕ) (N:VisitGrowth s n) (D:VisitGrowth s d) :
    VisitGrowth s (fun a=>sourceObsCap h (n a) (d a)) := by
  have P:=compose n (localFee h) N (localFee_growth h)
  let nn:Growing s:=⟨n,N⟩;let dd:Growing s:=⟨d,D⟩
  let loc:Growing s:=⟨fun a=>localFee h (n a),P⟩
  let c:=fun t:ℕ=>Growing.constant (s:=s) t
  let m:=nn+c (4*h);let v:=c (highLevel h);let fac:=c (10^6*h^2)
  let dHi:=fac*(v*(4*nn))
  let range:=(1+dHi*(2*c (100*extent h)+4))+((1+(4*nn)*(2*v+4))+(1+(v*(4*nn))*(2*fac+4))+4)+4
  let names:=((dd+16)^40+16)^8;let edges:=4*m^2+5*m+12
  exact (dd+m+m^2+dHi+range+names+c (shelfAxes h)+c (Shape.localShelf h)+edges+
    (3*m+3)+(loc+5)+((3*(m^2)+1)*(dd+2)+2)+4).bound
theorem observer_growth (r:A→ℕ) (R:VisitGrowth s r) :
    VisitGrowth s (fun a=>Shape.PreparedRow.observerToll (r a)) := by
  let x:Growing s:=⟨r,R⟩
  let q:=x*(2*x+5)+x+3
  let eq:=q+q+q+(2*x+1)+(2*(x+x)+1)+(2*x+1)+6
  let member:=x+q+(2*x+1)+x+4
  let point:=x+x+(eq+(x*(eq+q+(2*x+1)+4+2)+1)+3)+x+4
  let t:=member+point+(x+2*x+5)
  let st:=x+x+(2*(20*x)+5)+(8*(x+20*x)+8)+5
  let ri:=x+(x*(st+st+3+7*x+9+3)+2)+2*x+5
  exact (x+(x+x+x+4*x+7)+(x*(ri+ri+3+3)+2)+(st+2*x+5)+(5*t+12)+
    (x+x+2*x+6)+(x+(3*x+1)*(x+1)+(4*x+1)*(x+1)+4+6)+(x+3)).bound
theorem bankPrice_growth (m w work:A→ℕ) (host:ℕ) (M:VisitGrowth s m) (W:VisitGrowth s w) (T:VisitGrowth s work) :
    VisitGrowth s (fun a=>sourceBankPrice (m a) host (w a) (work a)) := by
  have C:VisitGrowth s (fun a=>treeCap (m a)):=by
    let x:=VisitGrowth.self (id:ℕ→ℕ)
    have L:VisitGrowth id (fun a:ℕ=>Perturbation.levels a):=((VisitGrowth.const 2).mul x).clog _
    exact compose m treeCap M ((((VisitGrowth.const 2).mul ((VisitGrowth.const 6).mul L)).add (VisitGrowth.const 2)).mul x)
  let x:Growing s:=⟨m,M⟩;let wd:Growing s:=⟨w,W⟩;let job:Growing s:=⟨work,T⟩
  let tr:Growing s:=⟨fun a=>treeCap (m a),C⟩;let hs:=Growing.constant (s:=s) host
  let a:=x^2;let d:=8*tr;let e:=4*x^2+5*x+12
  let bake:=fun c:Growing s=>(4*(x+2)^6*(c+1)+x^2+3)*(wd+2)+5
  let ts:=1+a*(hs+d*(wd+2)+5+4)+(4*a+1)+4
  let ba:=8*(a+1)^2*(wd+2)+(1+a*((3*a+2)*(wd+2)+bake d+4+4))+4
  exact (ts+job+x+(1+x*(2*x+4))+bake e+ba+12).bound
theorem wholeWire_growth (m N w v:A→ℕ) (M:VisitGrowth s m) (Q:VisitGrowth s N) (W:VisitGrowth s w) (V:VisitGrowth s v) :
    VisitGrowth s (fun a=>wholeWireBill (m a) (N a) (w a) (v a)) := by
  let x:Growing s:=⟨m,M⟩;let j:Growing s:=⟨N,Q⟩;let y:Growing s:=⟨w,W⟩;let z:Growing s:=⟨v,V⟩
  let small:=2*(1+3*(y+x+5))+4;let batch:=8+1+y*(2*y+3+x+5)
  let cell:=small+batch+3*y+24;let gather:=2*cell+2*j+3*y+30
  let cols:=2*(1+y*(25*(y+3)+x+8))+65*(2*(y+1)+1)+5
  let prod:=1+y*(100*((1+2*4*y)+y+2))+4
  let rhs:=2*y+(1+4*prod)+65*((1+8*y)+y+1)+y+12
  let row:=rhs+(8*(x+1)^2+(1+x*(cols+4))+3)+(4*x+1)+5
  let per:=gather+(2*j+y+20)+row+7
  let dy:=1+8*y;let raw:=(6*dy+6)+(1+x*(6*dy+6+4))+(4*x+1)+4
  exact ((1+z*(per+4))+(1+z*(raw+4)+(4*z+1)+3+(4*z+1)+3)+4).bound
#print axioms sourceObs_growth
#print axioms wholeWire_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
