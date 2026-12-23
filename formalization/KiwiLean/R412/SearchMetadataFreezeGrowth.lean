import KiwiLean.R412.SearchMetadataFreezeCase
/-! Close the cost of the new frozen rail, carrier/forbidden arrays,
ordered words and complete label-point matrix as fixed-host ordinary
polynomials. These are bounds on the actual emitted values and visits. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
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
    simp only [Grow,freezeFee];meter_poly
  exact Z.mono (fun a=>fullAxisFee a.rows a.o a.z a.cells a.row a.t a.base a.tags a.d)
theorem growsLabelBuild : Grow (fun a:PriceCase h k=>a.buildLabels.2) := by
  have I:=@growInput h k;have D:=@growD h k;have M:=@growM h k;have S:=(@growsRails h k).2.2
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.1.length):=growGround.2.1.mono fun _=>Nat.le_add_right ..
  have H:Grow (fun a:PriceCase h k=>a.labelAllowance):=by
    simp only [Grow,labelAllowance,markBudget,Shape.PreparedRow.bankQueryFee,equalBill] at S ⊢;meter_poly
  have Q:Grow (fun a:PriceCase h k=>labelBuildBill a.cache.labels.1.length a.m a.labelAllowance a.d):=by
    simp only [Grow,labelBuildBill,ForestMeter.crossCost];meter_poly
  exact Q.mono (fun a=>a.labelBill_real)
theorem growsThreshold : Grow (fun a:PriceCase h k=>a.buildingThreshold.1) ∧ Grow (fun a:PriceCase h k=>a.buildingThreshold.2) := by
  have I:Grow (fun a:PriceCase h k=>a.buildingDD.1):=growInput.mono (fun a=>a.trueCap.step)
  have L:Grow (fun a:PriceCase h k=>20000*a.buildingDD.1):=by unfold Grow;meter_poly
  have P:Grow (fun a:PriceCase h k=>1+a.buildingDD.1*(2*20000+4)):=by unfold Grow;meter_poly
  exact ⟨L.mono (fun a=>(unaryMul_val 20000 a.buildingDD.1).1.le),P.mono (fun a=>(unaryMul_val ..).2.le)⟩
theorem growsFrozenChart : Grow (fun a:PriceCase h k=>a.frozenGuard.2) ∧ Grow (fun a:PriceCase h k=>a.frozenBoard.2) := by
  have A:=(@growsRails h k).1;have R:=(@growsRails h k).2.1
  have E:Grow (fun a:PriceCase h k=>a.cache.edges.1.length):=growGround.2.2.1.mono fun _=>Nat.le_add_right ..
  have Y:Grow (fun a:PriceCase h k=>a.cache.rays.1.length):=growGround.2.2.2.mono fun _=>Nat.le_add_right ..
  have T:=(@growsThreshold h k).1;have H:=@growInput h k;have D:=@growD h k;have M:=@growM h k
  constructor
  · have Z:Grow (fun a:PriceCase h k=>Shape.guardBill a.cache.edges.1.length a.m a.cache.rays.1.length a.buildingThreshold.1
        a.d (allAxesCap h a.n) (axisRadFee h a.n a.d) a.inputBound):=by
      simp only [Grow,Shape.guardBill,Shape.pairFlagFee,ForestMeter.crossCost,farBill];meter_poly
    exact Z.mono fun a=>a.guardBill_real
  · have Z:Grow (fun a:PriceCase h k=>ForestMeter.crossCost a.m a.m*(a.d+1)+
      (1+a.m^2*(Shape.emitBill (Shape.boardShelf h) a.d a.buildingThreshold.1 (allAxesCap h a.n)
      (axisRadFee h a.n a.d) a.inputBound+4))+4):=by
      simp only [Grow,ForestMeter.crossCost,Shape.emitBill,farBill];meter_poly
    exact Z.mono fun a=>a.boardBill_real
#print axioms growsRailBuild
#print axioms growsLabelBuild
#print axioms growsFrozenChart
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
