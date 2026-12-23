import KiwiLean.R412.SearchStaticSweepInputs
import KiwiLean.R412.SearchStaticPricedQuality
import KiwiLean.R412.SearchTapePhysicalRatePower
import KiwiLean.R412.SearchTapeGrowthGame
import KiwiLean.R412.SearchTapeSupplyRows

/-! All fixed-host size functions used by the dynamic loop are evaluated
on the genuine printer. No polynomial depending on the in-flight random
word or on the choice of placement/script is permitted. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork FeeBounds ForestMeter
variable {h k:ℕ}
local notation "A" => PriceCase h k
local notation "n" => srcSize h k
abbrev sourceReg (a:A) (i:CoinReg):=(a.sweepSource.reg i).1
abbrev rowW (a:A):=1+8*a.wireBound
abbrev yWidth (a:A):=solutionBits a.w.numCols a.charge.1.length a.sweepSource.bitHeader (a.sourceReg .A)+1
abbrev layerBudget (a:A):=a.cartRate a.sweepSource.levels (a.sourceReg .M) a.yWidth
abbrev clockCells (a:A):=clockAddressCount a.m (a.sourceReg .R) (a.sourceReg .M) a.sweepSource.levels (a.sourceReg .T)
abbrev paintCells (a:A):=paintAddressCount a.m a.sweepSource.paint (a.sourceReg .M) (a.sourceReg .t)
abbrev slotCells (a:A):=slotAddressCount a.m a.sweepSource.edges a.sweepSource.paint (a.sourceReg .M)
theorem growSeed (f:SweepSource→ℕ)(v:∀p,f p≤p.size):Grow (fun a:A=>f a.sweepSource):=
  sweepSource_size.mono fun a=>v a.sweepSource
theorem growReg (v:CoinReg):Grow (fun a:A=>a.sourceReg v):=
  sweepSource_size.trans ((SweepSource.reg_priced v).1.pull (fun a:A=>a.sweepSource))
theorem growEdges :Grow (fun a:A=>a.sweepSource.edges):=growSeed _ fun p=>by dsimp only [SweepSource.size];omega
theorem growLevels :Grow (fun a:A=>a.sweepSource.levels):=growSeed _ fun p=>by dsimp only [SweepSource.size];omega
theorem growPaint :Grow (fun a:A=>a.sweepSource.paint):=growSeed _ fun p=>by dsimp only [SweepSource.size];omega
theorem growWindows :Grow (fun a:A=>a.sweepSource.window):=growSeed _ fun p=>by dsimp only [SweepSource.size];omega
theorem growHeader :Grow (fun a:A=>a.sweepSource.bitHeader):=growSeed _ fun p=>by dsimp only [SweepSource.size];omega
theorem growMatrixRows:Grow (fun a:A=>a.charge.1.length):=
  growNames.2.mono fun a=>a.storedQuality.1.le.trans (Nat.le_add_right ..)
theorem growRowW :Grow (fun a:A=>a.rowW):=(VisitGrowth.const 1).add ((VisitGrowth.const 8).mul growWidth)
theorem growYWidth :Grow (fun a:A=>a.yWidth):=(g_solutionBits growDimension growMatrixRows growHeader (growReg .A)).succ
theorem growLayerBudget:Grow (fun a:A=>a.layerBudget):=growActualCart _ _ _ growLevels (growReg .M) growYWidth
theorem growClockCells:Grow (fun a:A=>a.clockCells):=by
  let r:=@growReg h k;let v:=@growM h k;let c:=fun x:ℕ=>@Growth.const A n x
  exact (r .R).mul (((@growLevels h k).add (c 1)).mul ((((r .M).mul v).add (c 2)).mul ((r .T).mul ((r .M).mul v))))
theorem growPaintCells:Grow (fun a:A=>a.paintCells):=
  ((@growPaint h k).add (Growth.const 4)).mul ((growReg .t).mul ((growReg .M).mul growM))
theorem growSlotCells:Grow (fun a:A=>a.slotCells):=growEdges.mul (((@growPaint h k).add (Growth.const 4)).mul ((growReg .M).mul growM))
noncomputable def chargedGate (a:A):=pageGameBill a.m a.p.labels.length a.w.numCols a.charge.1.length a.w.numCols a.rowW
  a.sweepSource.bitHeader (a.sourceReg .A) (a.sourceReg .M) a.sweepSource.levels (a.sourceReg .T) a.clockCells
  (Classical.choose minCost_power) a.layerBudget a.layerBudget
theorem growChargedGate:Grow (fun a:A=>a.chargedGate):=
  g_pageGameBill (Classical.choose minCost_power) growM growLabelCount growDimension
    growMatrixRows growDimension growRowW growHeader (growReg .A) (growReg .M) growLevels (growReg .T)
    growClockCells growLayerBudget growLayerBudget
#print axioms growYWidth
#print axioms growChargedGate
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
