import KiwiLean.R412.SearchMetadataFreezeCase
/-! Close the cost of the new frozen rail, carrier/forbidden arrays,
ordered words and complete label-point matrix as fixed-host ordinary
polynomials. These are bounds on the actual emitted values and visits. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter SparseMeter BitWork
variable {h k:ℕ}
theorem growsRails : Grow (fun a:PriceCase h k=>allAxesCap h a.n) ∧
    Grow (fun a:PriceCase h k=>axisRadFee h a.n a.d) ∧ Grow (fun a:PriceCase h k=>a.markBudget) := by
  let d:=fun n:ℕ=>(n+2)^k
  have K:VisitGrowth id d:=by dsimp only [d];meter_poly
  have Z:=rail_bills_growth h d K
  exact ⟨Z.1.pull (fun a:PriceCase h k=>a.n),Z.2.1.pull (fun a:PriceCase h k=>a.n),
    Z.2.2.1.pull (fun a:PriceCase h k=>a.n)⟩
theorem growsRailBuild : Grow (fun a:PriceCase h k=>a.savedRails.2) := by
  have N:=@growN h k;have D:=@growD h k;have R:=(@growsRails h k).1
  have F:Grow (fun a:PriceCase h k=>allAxesFee h a.n):=(localFee_growth h).pull (fun a:PriceCase h k=>a.n) |>.mono
    (fun a=>by change allAxesFee h a.n≤allAxesFee h a.n+_+3;omega)
  have Z:Grow (fun a:PriceCase h k=>1+shelfAxes h*(allAxesFee h a.n+
      freezeFee (allAxesCap h a.n) (a.n+4*h) a.d (allAxesCap h a.n)+4+4)):=by
    let t:Growing (fun a:PriceCase h k=>a.n):=⟨_,R⟩;let kx:Growing (fun a:PriceCase h k=>a.n):=⟨_,D⟩
    let x:Growing (fun a:PriceCase h k=>a.n):=⟨_,N⟩;let pay:Growing (fun a:PriceCase h k=>a.n):=⟨_,F⟩
    let xx:=x+Growing.constant (4*h)
    let ff:=(1+xx*(t+t+t+kx+6+4))+8*(t+2)^2+(1+(t+1)*(t+kx+3+4))+(4*(t+1)+1)+6
    exact (1+Growing.constant (shelfAxes h)*(pay+ff+4+4)).bound
  exact Z.mono (fun a=>fullAxisFee a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d)
theorem growsLabelBuild : Grow (fun a:PriceCase h k=>a.buildLabels.2) := by
  have I:=@growInput h k;have D:=@growD h k;have M:=@growM h k;have S:=(@growsRails h k).2.2
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.1.length):=growGround.2.1.mono fun _=>Nat.le_add_right ..
  have H:Grow (fun a:PriceCase h k=>a.labelAllowance):=by
    let r:Growing (fun a:PriceCase h k=>a.n):=⟨_,I⟩;let m:Growing (fun a:PriceCase h k=>a.n):=⟨_,S⟩
    let kx:Growing (fun a:PriceCase h k=>a.n):=⟨_,D⟩
    let q:=r*(2*kx+5)+r+3;let eq:=q+q+q+(2*r+1)+(2*(r+r)+1)+(2*r+1)+6
    exact ((m+q+(2*r+1)+r+4)+(m+r+(eq+(r*(eq+q+(2*r+1)+4+2)+1)+3)+r+4)).bound
  have Q:Grow (fun a:PriceCase h k=>labelBuildBill a.cache.labels.1.length a.m a.labelAllowance a.d):=by
    let u:Growing (fun a:PriceCase h k=>a.n):=⟨_,L⟩;let v:Growing (fun a:PriceCase h k=>a.n):=⟨_,M⟩
    let c:Growing (fun a:PriceCase h k=>a.n):=⟨_,H⟩;let d:Growing (fun a:PriceCase h k=>a.n):=⟨_,D⟩
    let cross:=1+u*((4*v+1)+2*v+4)
    exact ((1+u*(c+d+4))+(1+u*(c+d+3+4))+(cross*(d+1)+(1+u*v*(c+d+3+4))+4)+5).bound
  exact Q.mono (fun a=>a.labelBill_real)
attribute [local irreducible] unaryMul in
theorem growsThreshold : Grow (fun a:PriceCase h k=>a.buildingThreshold.1) ∧ Grow (fun a:PriceCase h k=>a.buildingThreshold.2) := by
  have I:Grow (fun a:PriceCase h k=>a.buildingDD.1):=growInput.mono (fun a=>a.trueCap.step)
  have L:Grow (fun a:PriceCase h k=>20000*a.buildingDD.1):=(VisitGrowth.const 20000).mul I
  have P:Grow (fun a:PriceCase h k=>1+a.buildingDD.1*(2*20000+4)):=(VisitGrowth.const 1).add (I.mul (VisitGrowth.const (2*20000+4)))
  exact ⟨L.mono (fun a=>(unaryMul_val 20000 a.buildingDD.1).1.le),P.mono (fun a=>(unaryMul_val 20000 a.buildingDD.1).2.le)⟩
theorem growsFrozenChart : Grow (fun a:PriceCase h k=>a.frozenGuard.2) ∧ Grow (fun a:PriceCase h k=>a.frozenBoard.2) := by
  have A:=(@growsRails h k).1;have R:=(@growsRails h k).2.1
  have E:Grow (fun a:PriceCase h k=>a.cache.edges.1.length):=growGround.2.2.1.mono fun _=>Nat.le_add_right ..
  have Y:Grow (fun a:PriceCase h k=>a.cache.rays.1.length):=growGround.2.2.2.mono fun _=>Nat.le_add_right ..
  have T:=(@growsThreshold h k).1;have H:=@growInput h k;have D:=@growD h k;have M:=@growM h k
  let es:Growing (fun a:PriceCase h k=>a.n):=⟨_,E⟩;let ray:Growing (fun a:PriceCase h k=>a.n):=⟨_,Y⟩
  let m:Growing (fun a:PriceCase h k=>a.n):=⟨_,M⟩;let kx:Growing (fun a:PriceCase h k=>a.n):=⟨_,D⟩
  let d:Growing (fun a:PriceCase h k=>a.n):=⟨_,T⟩;let w:Growing (fun a:PriceCase h k=>a.n):=⟨_,A⟩
  let c:Growing (fun a:PriceCase h k=>a.n):=⟨_,R⟩;let u:Growing (fun a:PriceCase h k=>a.n):=⟨_,H⟩
  let far:=c+c+(2*d+5)+(2*d+5)+(8*(w+d)+8)+(8*(w+d)+8)+7
  let cross (a b:Growing (fun a:PriceCase h k=>a.n)):=1+a*((4*b+1)+2*b+4)
  constructor
  · have Z:Grow (fun a:PriceCase h k=>Shape.guardBill a.cache.edges.1.length a.m a.cache.rays.1.length a.buildingThreshold.1
        a.d (allAxesCap h a.n) (axisRadFee h a.n a.d) a.inputBound):=by
      let pair (q:Growing (fun a:PriceCase h k=>a.n)):=cross es m*(kx+1)+(1+es*m*(q+kx+3+4))+4
      let f:=u+(u+2*kx+5)+(ray*((far+2*kx+5)+3)+2)+6
      exact (pair (u+2*kx+5)+pair f+(1+m*(2+kx+4))+5).bound
    exact Z.mono fun a=>a.guardBill_real
  · have Z:Grow (fun a:PriceCase h k=>ForestMeter.crossCost a.m a.m*(a.d+1)+
      (1+a.m^2*(Shape.emitBill (Shape.boardShelf h) a.d a.buildingThreshold.1 (allAxesCap h a.n)
      (axisRadFee h a.n a.d) a.inputBound+4))+4):=by
      let s:Growing (fun a:PriceCase h k=>a.n):=Growing.constant (Shape.boardShelf h)
      let p:=(4*s+1)*(kx+1)+4;let v:=s*(far+3)+2+3
      let bill:=(u+u+6+(3*s+1)*(kx+1)+4)+(1+s*(p+v+kx+5+3))+4
      exact (cross m m*(kx+1)+(1+m^2*(bill+4))+4).bound
    exact Z.mono fun a=>a.boardBill_real
#print axioms growsRailBuild
#print axioms growsLabelBuild
#print axioms growsFrozenChart
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
