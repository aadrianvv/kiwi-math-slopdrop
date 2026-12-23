import KiwiLean.R412.SearchStaticSourceBudgets
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h k:ℕ}
theorem growFullDesk : Grow (fun a:PriceCase h k=>a.desk.2) := by
  have P:Grow (fun a:PriceCase h k=>a.cache.points.2):=growGround.1.mono (fun _=>Nat.le_add_left ..)
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.2):=growGround.2.1.mono (fun _=>Nat.le_add_left ..)
  have B:=bankPrice_growth (fun a:PriceCase h k=>a.m) (fun a=>a.d) (fun a=>a.cache.points.2)
    (Executable.stock h).shape.length growM growD P
  have I:=@growInput h k
  have E:Grow (fun a:PriceCase h k=>sourceBankPrice a.m (Executable.stock h).shape.length a.d a.cache.points.2+
      a.cache.labels.2+a.inputBound+a.inputBound+a.inputBound*21+12):=
    (growthOf B+growthOf L+growthOf I+growthOf I+growthOf I*21+12).bound
  apply E.mono;intro a
  let v:=distanceCash h a.z.2.key.level.val a.z.1.val;let R:=rangeCash h v
  let f:=fromTreePayload a.rows a.o a.z a.hits (Executable.stock h).shape.length a.d
  have F:f.fee≤sourceBankPrice a.m (Executable.stock h).shape.length a.d a.cache.points.2:=by
    rw [a.size_m];exact payload_build_fee a.rows a.o a.z a.hits _ a.d a.G a.graph a.conn a.two a.trees
  have X:R.2≤a.inputBound:=a.trueCap.range
  have V:v.2≤a.inputBound:=(show v.2≤R.2 by change v.2≤_+v.2+4;omega).trans X
  have U:v.1≤a.inputBound:=a.trueCap.step
  change f.fee+a.cache.labels.2+v.2+R.2+v.1*21+12≤_;gcongr
theorem growKeptFee : Grow (fun a:PriceCase h k=>(a.desk.1.kept a.w).2) := by
  have J:=@growInput h k;have D:=@growD h k
  have R:Grow (fun a:PriceCase h k=>Shape.PreparedRow.memberToll a.inputBound):=by
    let r:=growthOf J
    exact (r+(r*(2*r+5)+r+3)+(2*r+1)+r+4).bound
  have E:Grow (fun a:PriceCase h k=>1+a.inputBound*(Shape.PreparedRow.memberToll a.inputBound+a.d+4)):=
    (1+growthOf J*(growthOf R+growthOf D+4)).bound
  apply E.mono;intro a;let v:=a.desk.1
  apply (selectLive_work a.d (v.keep a.w) v.rawLabels _ (fun i _=>a.w.bound_member _ _ a.trueCap i)).trans
  gcongr;exact a.trueCap.labels
#print axioms growFullDesk
#print axioms growKeptFee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
