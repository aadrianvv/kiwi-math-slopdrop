import KiwiLean.R412.SearchTapeFeeInputs
import KiwiLean.R412.SearchTapeFeePortals
import KiwiLean.R412.SearchMetadataOrdinalLabels
/-! Bind the full real per-record budget. A publisher bound is required
only on the actual finite reports that were concretely computed: no
bound on discarded or hypothetical LP points is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "S" => a.sweepSource

def parseCap:=supplyParseBill a.m (S).edges (a.sourceReg .R) (a.sourceReg .M) (S).levels (S).paint (S).window
  (a.sourceReg .T) (a.sourceReg .t)
def receiveCap:=a.parseCap+(2*(S).levels+1)+a.ordinalBuildBudget+registerFee S+6
noncomputable def positiveCap (final:ℕ):=registerFee S+a.ordinalBuildBudget+a.receiveCap+
  (a.chargedGate+(a.saveFee+(a.savedPaintFee+final+4)+4)+4)+(a.sourceReg .M)+8
theorem growParseCap:Grow (fun a:PriceCase h k=>a.parseCap):=by
  let x:=@growM h k;let e:=@growEdges h k;let R:=@growReg h k .R;let r:=@growReg h k .M
  let z:=@growLevels h k;let l:=@growPaint h k;let w:=@growWindows h k;let T:=@growReg h k .T;let t:=@growReg h k .t
  have C:=@growClockCells h k;have P:=@growPaintCells h k;have G:=@growSlotCells h k
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.const 2) (Growth.mul C (Growth.add (Growth.const 5) (Growth.mul (Growth.const 3) (Growth.add r (Growth.const 5)))))) (Growth.add (Growth.const 2) (Growth.mul P (Growth.add (Growth.const 5) (Growth.mul (Growth.const 3) (Growth.add r (Growth.const 5))))))) (Growth.add (Growth.const 2) (Growth.mul G (Growth.add (Growth.const 5) (Growth.mul (Growth.const 3) w))))) (Growth.mul (Growth.const 12) (Growth.pow (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add C P) G) x) e) R) r) z) l) w) T) t) (Growth.const 2)) 2))) (Growth.const 9))
theorem growPositiveCap (f:PriceCase h k→ℕ)(hf:Grow f):Grow (fun a=>a.positiveCap (f a)):=by
  have Rs:VisitGrowth (srcSize h k) (fun a:PriceCase h k=>a.sweepSource.size):=@sweepSource_size h k
  have Rr:VisitGrowth (fun a:PriceCase h k=>a.sweepSource.size) (fun a=>registerFee a.sweepSource):=by
    obtain ⟨j,J⟩:=registerFee_growth
    exact ⟨j,fun a=>J a.sweepSource⟩
  have r:Grow (fun a:PriceCase h k=>registerFee a.sweepSource):=
    @VisitGrowth.trans (PriceCase h k) (srcSize h k) (fun a=>a.sweepSource.size)
      (fun a=>registerFee a.sweepSource) Rs Rr
  have o:=@growOrdinalBuild h k;have l:=@growLevels h k;have M:=@growReg h k .M
  have p:=@growParseCap h k;have g:=@growChargedGate h k;have s:=(@growReportPortals h k).2.2.2.2.1
  have t:=(@growPaintPortals h k).2.2.2
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add r o) (Growth.add (Growth.add (Growth.add (Growth.add p (Growth.add (Growth.mul (Growth.const 2) l) (Growth.const 1))) o) r) (Growth.const 6))) (Growth.add (Growth.add g (Growth.add (Growth.add s (Growth.add (Growth.add t hf) (Growth.const 4))) (Growth.const 4))) (Growth.const 4))) M) (Growth.const 8))

#print axioms growParseCap
#print axioms growPositiveCap
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
