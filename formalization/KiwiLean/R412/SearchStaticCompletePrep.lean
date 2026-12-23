import KiwiLean.R412.SearchStaticDeskWork
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
attribute [local irreducible] Shape.PreparedRow.groundCache Shape.PreparedRow.produceColumns Shape.PreparedRow.produceRows actualDesk scaleBank baseSeeds
abbrev prepTally (a:PriceCase h k):=prepOnRecord a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits
theorem growPrepTally : Grow (fun a:PriceCase h k=>a.prepTally) := by
  have P:Grow (fun a:PriceCase h k=>a.cache.points.2):=growGround.1.mono (fun _=>Nat.le_add_left ..)
  have E:Grow (fun a:PriceCase h k=>a.cache.edges.2):=growGround.2.2.1.mono (fun _=>Nat.le_add_left ..)
  have R:Grow (fun a:PriceCase h k=>a.cache.rays.2):=growGround.2.2.2.mono (fun _=>Nat.le_add_left ..)
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.2):=growGround.2.1.mono (fun _=>Nat.le_add_left ..)
  have C:Grow (fun a:PriceCase h k=>a.col.seq.2):=growNames.1.mono (fun _=>Nat.le_add_left ..)
  have V:Grow (fun a:PriceCase h k=>a.visits.seq.2):=growNames.2.mono (fun _=>Nat.le_add_left ..)
  have D:=@growFullDesk h k;have F:=@growKeptFee h k;have M:=@growM h k;have I:=@growLabelCount h k
  have S:Grow (fun a:PriceCase h k=>a.denSeeds.2):=growSeeds.mono (fun _=>by omega)
  have B:Grow (fun a:PriceCase h k=>a.scales.2):=growScales.mono (fun a=>a.scales_small.1)
  change VisitGrowth _ (fun a:PriceCase h k=>a.cache.points.2+a.cache.edges.2+a.cache.rays.2+a.cache.labels.2+
    a.col.seq.2+a.visits.seq.2+a.desk.2+(a.desk.1.kept a.w).2+a.m+a.p.labels.length+a.denSeeds.2+a.scales.2)
  exact (growthOf P+growthOf E+growthOf R+growthOf L+growthOf C+growthOf V+growthOf D+growthOf F+
    growthOf M+growthOf I+growthOf S+growthOf B).bound
#print axioms growPrepTally
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
