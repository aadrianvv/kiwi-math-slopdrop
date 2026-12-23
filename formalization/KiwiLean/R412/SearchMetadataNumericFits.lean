import KiwiLean.R412.SearchMetadataBucketInputs
import KiwiLean.R412.SearchMetadataImageCase
import KiwiLean.R412.SearchMetadataFreezeCase
import KiwiLean.R412.SearchStaticSourceBudgets
/-! Genuine common bit width for every scalar kept by the snapshot,
including the changing scale access, plus the cost of copying its
actual fraction tape. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k)
def scalarBudget:=a.scaleBound+a.scaleBound+a.denSeeds.1.K.length+a.inputBound+a.m*a.m+
  directions h+extent h+1000000*extent h+12
theorem growScalarBudget : Grow (fun a:PriceCase h k=>a.scalarBudget) := by
  have K:Grow (fun a:PriceCase h k=>a.denSeeds.1.K.length):=growSeeds.mono (fun _=>by omega)
  have S:=@growScales h k;have I:=@growInput h k;have M:=@growM h k
  let c (n:ℕ):Growing (srcSize h k):=⟨fun _=>n,VisitGrowth.const n⟩
  exact (growthOf S+growthOf S+growthOf K+growthOf I+growthOf M*growthOf M+c (directions h)+c (extent h)+c (1000000*extent h)+12).bound
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "IMG" => (a.currentImage p scr).1
def fitScalar (q:Fraction) (u:ℕ):Prop:=q.valid ∧ q.width≤u ∧ (readMass q).2≤u
theorem all_scalars_fit (j:ℕ) :
    fitScalar (IMG).density a.scalarBudget ∧ fitScalar (IMG).K a.scalarBudget ∧ fitScalar (IMG).bRat a.scalarBudget ∧
    fitScalar (IMG).D a.scalarBudget ∧ fitScalar (IMG).delta a.scalarBudget ∧ fitScalar (IMG).norm a.scalarBudget ∧
    (clockScale (IMG).scaleBank j).1.valid ∧ (clockScale (IMG).scaleBank j).1.width+(clockScale (IMG).scaleBank j).2≤a.scalarBudget := by
  have T:=snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits a.G a.graph a.conn a.two a.trees
  have L:a.buildLabels.1.active=a.p.labels:=T.1.trans a.truePorts.labels.symm
  have V:0<a.m:=(by decide:0<2).trans_le (a.two.trans a.sizes.1)
  have M:=massWire_spec a.m V
  have D:a.buildingDD.1≤a.inputBound:=a.trueCap.step
  have A:(IMG).K=(wrapNatural (a.denSeeds.1.K,1)).1:=by
    change (wrapNatural ((baseSeeds h a.z.2.key.level.val a.m a.z.1.val a.buildLabels.1.active.length).1.K,1)).1=_
    rw [L]
  have K:=wrapNatural_spec (a.denSeeds.1.K,1)
  have S:=wrapNatural_spec (scaleRead a.scales.1 j)
  have U:=a.scales_small.2 j
  have F (q:Fraction) (v:ℕ) (Q:q.valid) (W:q.width≤v) (H:v+3≤a.scalarBudget):fitScalar q a.scalarBudget:=
    ⟨Q,by omega,by change q.width+3≤_;omega⟩
  have Fnat (n:ℕ) (J:n+1+3≤a.scalarBudget):fitScalar (naturalWire n).1 a.scalarBudget:=
    F _ (n+1) (naturalWire_spec n).2.1 (naturalWire_spec n).2.2.1 J
  rw [A]
  refine ⟨F _ _ M.2.1 M.2.2.1 ?_,F _ _ K.2.1 K.2.2.1 ?_,Fnat _ ?_,Fnat _ ?_,Fnat _ ?_,Fnat _ ?_,
    S.2.1,?_⟩
  · unfold scalarBudget;omega
  · change a.denSeeds.1.K.length+1+3≤_;unfold scalarBudget;omega
  · unfold scalarBudget;omega
  · change a.buildingDD.1+1+3≤_;unfold scalarBudget;omega
  · unfold scalarBudget;omega
  · unfold scalarBudget;omega
  · let z:=scaleRead a.scales.1 j
    have H:z.1.length+z.2≤a.scaleBound:=U
    have X:(wrapNatural z).1.width≤z.1.length+1:=S.2.2.1
    have Y:(wrapNatural z).2=z.2+z.1.length+4:=S.2.2.2
    change (wrapNatural z).1.width+(wrapNatural z).2≤_;unfold scalarBudget;omega
#print axioms growScalarBudget
#print axioms all_scalars_fit
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
