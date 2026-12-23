import KiwiLean.R412.SearchMetadataImageCase
import KiwiLean.R412.SearchMetadataFreezeGrowth
import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchStaticCompletePrep
/-! Price the one-time physical image. Shared source forest, chart scale
seeds and sparse alphabet are paid on this row as well. The bound is
independent of which fixed placement/script and of every trial's output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter SparseMeter BitWork
variable {h k:ℕ} (a:PriceCase h k)
abbrev bank := fromTreePayload a.rows a.o a.z a.hits (Executable.stock h).shape.length a.d
abbrev extras :=
  a.savedRails.2+a.buildingThreshold.2+a.frozenGuard.2+a.frozenBoard.2+a.buildLabels.2+
    (naturalWire (directions h)).2+(naturalWire a.buildingDD.1).2+(naturalWire (extent h)).2+
    (naturalWire (1000000*extent h)).2+(massWire a.m).2+a.q.levels.2+40
private theorem wireBillG {A:Type} {s:A→ℕ} (u:Growing s) :
    VisitGrowth s (fun a=>naturalWireBill (u.read a)):=
  ((1+u*(25*(u+3)+4))+(u+1)+4).bound
private theorem massBillG {A:Type} {s:A→ℕ} (u:Growing s) :
    VisitGrowth s (fun a=>(1+u.read a*(2*u.read a+4))+naturalWireBill (u.read a*u.read a)+3):=
  ((1+u*(2*u+4))+(⟨_,wireBillG (u*u)⟩:Growing s)+3).bound
attribute [local irreducible] Shape.PreparedRow.groundCache Shape.PreparedRow.produceColumns baseSeeds scaleBank unaryMul naturalWire massWire
theorem growExtras : Grow (fun a:PriceCase h k=>a.extras) := by
  have B:=@growsRailBuild h k;have T:=(@growsThreshold h k).2;have Q:=(@growsFrozenChart h k).1
  have R:=(@growsFrozenChart h k).2;have L:=@growsLabelBuild h k;have M:=@growM h k
  have D:Grow (fun a:PriceCase h k=>a.buildingDD.1):=growInput.mono fun a=>a.trueCap.step
  have V:Grow (fun a:PriceCase h k=>naturalWireBill a.buildingDD.1):=wireBillG (growthOf D)
  have W:Grow (fun a:PriceCase h k=>(naturalWire a.buildingDD.1).2):=V.mono (fun a=>(naturalWire_spec _).2.2.2)
  have Mass:Grow (fun a:PriceCase h k=>(1+a.m*(2*a.m+4))+naturalWireBill (a.m*a.m)+3):=massBillG (growthOf M)
  have MM:Grow (fun a:PriceCase h k=>(massWire a.m).2):=Mass.mono (fun a=>(massWire_spec _ ((by decide : 0<2).trans_le (a.two.trans a.sizes.1))).2.2.2)
  have levels:Grow (fun a:PriceCase h k=>a.q.levels.2):=growD.mono (fun a=>a.caps.level.2)
  let litv (n:ℕ):Growing (srcSize h k):=⟨fun _=>n,VisitGrowth.const n⟩
  exact (growthOf B+growthOf T+growthOf Q+growthOf R+growthOf L+litv (naturalWire (directions h)).2+
    growthOf W+litv (naturalWire (extent h)).2+litv (naturalWire (1000000*extent h)).2+growthOf MM+growthOf levels+40).bound
def snapshotAllowance (a:PriceCase h k):=a.prepTally+a.desk.2+a.denSeeds.1.K.length+a.extras
theorem growsImage : Grow (fun a:PriceCase h k=>a.snapshotAllowance) := by
  have K:Grow (fun a:PriceCase h k=>a.denSeeds.1.K.length):=growSeeds.mono (fun _=>by omega)
  exact (growthOf growPrepTally+growthOf growFullDesk+growthOf K+growthOf growExtras).bound
#print axioms growsImage
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
