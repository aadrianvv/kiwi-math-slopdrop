import KiwiLean.R412.SearchMetadataLookupExtent
import KiwiLean.R412.SearchMetadataWireSizes
import KiwiLean.R412.SearchStaticGrowthCircuit
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
def finiteFlags (h:ℕ):=Finset.univ.sup (fun b:Shape h=>Fintype.card b.Cells+Fintype.card b.Nodes+
  Fintype.card (b.Cells×b.Nodes)+b.scriptCap+5)
theorem finiteFlags_le {h:ℕ} (b:Shape h):Fintype.card b.Cells≤finiteFlags h ∧ Fintype.card b.Nodes≤finiteFlags h ∧
    Fintype.card (b.Cells×b.Nodes)≤finiteFlags h ∧ b.scriptCap≤finiteFlags h:=by
  have B:Fintype.card b.Cells+Fintype.card b.Nodes+Fintype.card (b.Cells×b.Nodes)+b.scriptCap+5≤finiteFlags h:=
    Finset.le_sup (f:=fun a:Shape h=>Fintype.card a.Cells+Fintype.card a.Nodes+Fintype.card (a.Cells×a.Nodes)+a.scriptCap+5) (Finset.mem_univ _)
  omega
theorem fieldFee_growth {A:Type} {s:A→ℕ} (z:Growing s) : VisitGrowth s (fun a=>Snapshot.fieldFee (z.read a)):=by
  let g:=(3*z+2)*(z+1)+z+3;let l:=1+z*(z+6)+4;let c:=(3*z+4)*(z+1)+7
  exact (g+g+c+l+z*(2*z+5)+z+z+32).bound
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
def lookupSize:=a.m+a.n+a.d+a.inputBound+a.cache.labels.1.length+a.cache.labels.1.length*a.m+
    a.cache.edges.1.length*a.m+(a.n+4*h)+finiteFlags h+10
theorem lookupSize_grows :Grow (fun a:PriceCase h k=>a.lookupSize):=by
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.1.length):=growGround.2.1.mono fun _=>Nat.le_add_right ..
  have E:Grow (fun a:PriceCase h k=>a.cache.edges.1.length):=growGround.2.2.1.mono fun _=>Nat.le_add_right ..
  let m:=growthOf (@growM h k);let n:=growthOf (@growN h k);let c (v:ℕ):Growing (srcSize h k):=⟨fun _=>v,VisitGrowth.const v⟩
  exact (m+n+growthOf growD+growthOf growInput+growthOf L+growthOf L*m+growthOf E*m+(n+c (4*h))+c (finiteFlags h)+10).bound
theorem lookupFee_grows:Grow (fun a:PriceCase h k=>Snapshot.fieldFee a.lookupSize):=fieldFee_growth (growthOf lookupSize_grows)
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
local notation "PG" => a.expectedPage H scr p
local notation "SS" => (PG).img
local notation "DD" => ((SS).ordinals (PG).keys).1
theorem actual_lookup_extent : (SS).LookupExtent DD a.lookupSize:=by
  have X:=a.metadata_live_sizes p scr;have L:=a.metadata_flag_sizes p scr;have P:=a.metadata_static_sizes p scr
  have F:=a.metadata_forest_sizes p scr;have H:=finiteFlags_le a.z.2.key
  let t:=a.lookupSize
  have A:a.m≤t ∧ a.d≤t ∧ a.inputBound≤t ∧ a.cache.labels.1.length≤t ∧ a.cache.labels.1.length*a.m≤t ∧
      a.cache.edges.1.length*a.m≤t ∧ a.n+4*h≤t ∧ finiteFlags h≤t:=by dsimp only [t,lookupSize];omega
  exact ⟨X.1.le.trans A.1,X.2.1.le.trans A.2.2.2.1,X.2.2.1.le.trans (H.1.trans A.2.2.2.2.2.2.2),
    X.2.2.2.1.le.trans A.2.1,X.2.2.2.2.trans A.2.2.2.2.2.2.1,L.1.le.trans A.2.2.2.1,L.2.1.le.trans A.2.2.2.2.1,
    L.2.2.2.1.le.trans A.2.2.2.2.2.1,L.2.2.2.2.trans A.1,P.1.le.trans (H.2.2.1.trans A.2.2.2.2.2.2.2),
    F.1.trans A.2.2.1,fun x y=>(F.2 x y).trans A.2.2.1⟩
theorem actual_lookup_fees [Nonempty a.z.2.key.Cells] :
    (SS).LookupFees DD (PG).keys a.lookupSize (Snapshot.fieldFee a.lookupSize):=
  (SS).lookupFees DD (PG).keys a.lookupSize (a.actual_lookup_extent p scr)
#print axioms lookupFee_grows
#print axioms actual_lookup_fees
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
