import KiwiLean.R412.SearchTapeDrawFees
import KiwiLean.R412.SearchTapeSendContract
import KiwiLean.R412.SearchTapeExpectedAttempt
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
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
local notation "sh" b => codeSheet C (P).img.points (books).es.data (List.ofFn b)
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
  have r:Grow (fun a:PriceCase h k=>registerFee a.sweepSource):=sweepSource_size.trans (registerFee_growth.pull (fun a=>a.sweepSource))
  have o:=@growOrdinalBuild h k;have l:=@growLevels h k;have M:=@growReg h k .M
  have p:=@growParseCap h k;have g:=@growChargedGate h k;have s:=(@growReportPortals h k).2.2.2.2.1
  have t:=(@growPaintPortals h k).2.2.2
  exact (Growth.add (Growth.add (Growth.add (Growth.add (Growth.add r o) (Growth.add (Growth.add (Growth.add (Growth.add p (Growth.add (Growth.mul (Growth.const 2) l) (Growth.const 1))) o) r) (Growth.const 6))) (Growth.add (Growth.add g (Growth.add (Growth.add s (Growth.add (Growth.add t hf) (Growth.const 4))) (Growth.const 4))) (Growth.const 4))) M) (Growth.const 8))

theorem positive_budget (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words) (J:ℕ)
    (send:a.KeptSendFee p s placed bits b J):
    ((P).tryPositive raw (List.ofFn b) ((P).storedSubmit bits)).2≤a.positiveCap J:=by
  let fee:=registerFee S
  let r:=(dev).reportSheet M (C).l
  let submit:=a.senderForCode p s placed bits (List.ofFn b)
  let paint:=fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)
  let gate:=(cart).attempt (C).positive (C).bits A raw (sh b)
  let post:=(dev).post (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M) paint
  have last (q) (live:gate.1=some(some q)):(post q submit).2≤a.saveFee+(a.savedPaintFee+J+4)+4:=by
    apply (dev).post_fee
    intro st kept
    exact ⟨(a.reachedFees p s b q live st kept).1,(a.reachedPaint p s b q live st kept).1,send q live st kept⟩
  have cap:=(chainWire_fee gate (fun q=>post q submit) _ last).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (a.trueGateFee p s b) _) 4)
  have receipt:=a.expectedRegisters p s placed
  have eq: (P).source=S:=receipt.src.trans (a.sweep_code p s).symm
  have reg:(readSupplyRegisters P).2=fee:=(readSupply_fee P).trans (congrArg registerFee eq)
  have ord:((P).img.ordinals (P).keys).2≤a.ordinalBuildBudget:=a.ordinal_setup_fee p s
  obtain ⟨_,_,px,_,_,ex⟩:=a.priceSizes p s
  obtain ⟨lv,_,_,_,mass,_,rounds,tries,count,_⟩:=a.priceRegisters p s
  have N:(P).img.degreeMax=(S).levels:=(a.pageDims p s).1.trans lv.symm
  have R:(P).regs.outer=a.sourceReg .R:=receipt.rounds.trans ((congrArg (outer (C).m) receipt.cut).trans rounds.symm)
  have MM:(P).regs.M=a.sourceReg .M:=receipt.width.trans mass.symm
  have T:(P).regs.attempts=a.sourceReg .T:=receipt.inner.trans tries.symm
  have tt:(P).regs.paintTries=a.sourceReg .t:=receipt.paint.trans count.symm
  have Rec:=(P).receiveReal_fee (List.ofFn b)
  rw [px,ex,N,R,MM,T,tt,eq,reg] at Rec
  have recv:((P).receiveReal (List.ofFn b)).2≤a.receiveCap:=Rec.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ord _) _) 6)
  rw [a.try_expected_eq p s placed bits (List.ofFn b) raw]
  dsimp only [positiveCap];rw [reg,MM]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ord _) recv) cap) _) 8
#print axioms positive_budget
#print axioms growPositiveCap
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
