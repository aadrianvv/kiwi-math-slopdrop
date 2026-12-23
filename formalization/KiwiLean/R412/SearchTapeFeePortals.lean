import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchTapeSheetReads
import KiwiLean.R412.SearchTapeMetricSizePower
import KiwiLean.R412.SearchTapeReportCapNames
import KiwiLean.R412.SearchTapeReportGrowth
import KiwiLean.R412.SearchTapeGrowthPaint

/-! Uniform caps for the precise live callback delivered by the optimizer,
report and fresh paint stages. These are ordinary bit/iteration bounds on
every record, including false candidates and arbitrarily selected coins. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork FeeBounds ForestMeter BoardMeter ReportPrice
variable {h k:ℕ}
set_option quotPrecheck false
local notation "A" => PriceCase h k
local notation "sz" => srcSize h k
abbrev sourcePart (a:A):=a.probeBox (a.sourceReg .M) a.yWidth
abbrev savedOld (a:A):=a.oldBox a.m a.p.labels.length a.sweepSource.levels (a.sourceReg .M) a.yWidth
abbrev savedDir (a:A):=a.terminalDirs (a.sourceReg .M) a.yWidth
abbrev savedJoint (a:A):=a.terminalJoint a.sweepSource.levels (a.sourceReg .M) a.yWidth a.savedOld
abbrev savedDist (a:A):QueryCap:=⟨a.savedJoint.width+1,oldLookup a.m a.addressCash⟩
abbrev savedScore (a:A):=score a.sweepSource.levels (a.sourceReg .M) a.railBox a.scalarBox a.scalarBox a.sourcePart a.rightCash
abbrev savedAmp (a:A):=amp a.scalarBox a.sweepSource.paint (a.sourceReg .M)
abbrev savedLong (a:A):=long a.scalarBox ⟨a.savedAmp.width,2⟩
  ⟨(peakRead a.sweepSource.edges a.addressCash a.savedScore.width).width,2⟩ (lip a.sweepSource.paint (a.sourceReg .M)) a.m
abbrev saveFee (a:A):=postBill a.m a.sweepSource.edges a.sweepSource.levels (a.sourceReg .M) a.sweepSource.paint
  a.savedJoint a.railBox a.scalarBox a.scalarBox a.sourcePart a.scalarBox a.rightCash a.addressCash
abbrev levelReadFee (a:A):=(1+a.paintCells*(paintCompare a.sweepSource.paint (a.sourceReg .M) (a.sourceReg .t) a.addressCash+3))+
  (2+3*(a.sourceReg .M+5))+3
abbrev sharedReadFee (a:A):=(1+a.slotCells*(slotCompare a.sweepSource.paint (a.sourceReg .M) a.addressCash a.addressCash+3))+
  (2+3*a.sweepSource.window)+3
abbrev colourKeyFee (a:A):=2*(a.sourceReg .M)+2+a.addressCash+3
abbrev savedPaintFee (a:A):=metricBill a.m a.savedDist.fee a.savedDist.width+
  paintShelf a.m a.sweepSource.paint (a.sourceReg .M) (a.sourceReg .t) a.savedDist.width a.levelReadFee
    a.savedDist.fee a.colourKeyFee+4

theorem growPortalSeeds: QueryCap.Grows sz (fun a:A=>a.railBox) ∧ QueryCap.Grows sz (fun a:A=>a.scalarBox) ∧
    Grow (fun a:A=>a.rightCash) ∧ Grow (fun a:A=>a.addressCash) ∧ QueryCap.Grows sz (fun a:A=>a.sourcePart) ∧
    Grow (fun a:A=>a.boardTableCash):=by
  let c:=fun t:ℕ=>@Growth.const A sz t
  have n:=@growM h k;have d:=@growD h k
  have b:Growth (id:ℕ→ℕ) (fun n=>(n+2)^k):=((Growth.self _).add (Growth.const 2)).pow k
  let R:=rail_bills_growth h _ b
  let x:=fun a:A=>a.n
  have raw:QueryCap.Grows sz (fun a:A=>a.railBox):=⟨(R.1.pull x).add (c 2),R.2.2.2.1.pull x⟩
  have right:Grow (fun a:A=>a.rightCash):=((R.2.2.2.2.pull x).add (R.2.2.1.pull x)).add (c 3)
  have addr:Grow (fun a:A=>a.addressCash):=by
    exact (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.add (Growth.const 1) (Growth.mul n (Growth.add d (Growth.const 4)))) (Growth.const 3))) (Growth.add (Growth.mul (Growth.const 2) n) (Growth.const 2))) (Growth.const 4)) (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add (Growth.add (Growth.const 1) (Growth.mul (Growth.const (shelfAxes h)) (Growth.add d (Growth.const 4)))) (Growth.const 3))) (Growth.add (Growth.mul (Growth.const 2) (Growth.const (shelfAxes h))) (Growth.const 2))) (Growth.const 4)))
  have board:Grow (fun a:A=>a.boardTableCash):=by
    exact (Growth.add (Growth.mul (Growth.add (Growth.mul (Growth.const 3) (Growth.pow n 2)) (Growth.const 1)) (Growth.add (Growth.mul (Growth.const 2) d) (Growth.const 3))) (Growth.const 4))
  exact ⟨raw,⟨growScalarBudget,growScalarBudget⟩,right,addr,(growPhysicalWidths _ _ (growReg .M) growYWidth).2.2.2.1,board⟩
theorem growOldPortal:QueryCap.Grows sz (fun a:A=>a.savedOld):=by
  have b:=g_metricBits (@growM h k) (growReg .M) growLevels growDimension growLabelCount
    ((growLayerBudget.add growYWidth).add (Growth.const 1))
  have r:=@growLayerBudget h k;have g:=@growM h k
  constructor
  · exact b.succ
  exact (Growth.add (Growth.const 1) (Growth.mul (Growth.mul g g) (Growth.add (Growth.mul (Growth.const 2) r) (Growth.const 6))))
theorem growJointPortal:QueryCap.Grows sz (fun a:A=>a.savedJoint):=by
  obtain ⟨raw,b,right,_,part,board⟩:=@growPortalSeeds h k
  exact growsJoint growLevels growD (Growth.const _) board (growsDir raw b part right) b growOldPortal
theorem growReportPortals:QueryCap.Grows sz (fun a:A=>a.savedDist) ∧ QueryCap.Grows sz (fun a:A=>a.savedScore) ∧
    QueryCap.Grows sz (fun a:A=>a.savedAmp) ∧ QueryCap.Grows sz (fun a:A=>a.savedLong) ∧
    Grow (fun a:A=>a.saveFee) ∧ Grow (fun a:A=>bankScoreFee a.sweepSource.edges a.m a.addressCash) ∧
    Grow (fun a:A=>bankLengthFee a.sweepSource.edges a.addressCash):=by
  obtain ⟨raw,b,right,c,part,_⟩:=@growPortalSeeds h k
  let M:=@growReg h k .M
  have J:=@growJointPortal h k
  have n:=@growM h k
  have D:QueryCap.Grows sz (fun a:A=>a.savedDist):=by
    exact ⟨J.1.succ,(Growth.add (Growth.const 1) (Growth.mul (Growth.mul n n) (Growth.add (Growth.mul (Growth.const 2) c) (Growth.const 6))))⟩
  have sc:=score_growth growLevels M right raw b b part
  have amp:=amp_growth b growPaint M
  have peak:=peak_growth growEdges c sc.1
  have long:=long_growth b (show QueryCap.Grows sz (fun a:A=>⟨a.savedAmp.width,2⟩) from ⟨amp.1,Growth.const 2⟩)
    (show QueryCap.Grows sz (fun a:A=>⟨(peakRead a.sweepSource.edges a.addressCash a.savedScore.width).width,2⟩) from ⟨peak.1,Growth.const 2⟩)
    (lip_growth growPaint M) n
  exact ⟨D,sc,amp,long,growsPost n growEdges growPaint M growLevels J raw b b part b right c,stored_score_fee_growth growEdges n c⟩
theorem growPaintPortals:Grow (fun a:A=>a.levelReadFee) ∧ Grow (fun a:A=>a.sharedReadFee) ∧
    Grow (fun a:A=>a.colourKeyFee) ∧ Grow (fun a:A=>a.savedPaintFee):=by
  have M:=@growReg h k .M;have t:=@growReg h k .t;have l:=@growPaint h k;have w:=@growWindows h k
  have addr:=(@growPortalSeeds h k).2.2.2.1;have p:=@growPaintCells h k;have s:=@growSlotCells h k
  have P:Grow (fun a:A=>a.levelReadFee):=by
    have pc:Grow (fun a:A=>paintCompare a.sweepSource.paint (a.sourceReg .M) (a.sourceReg .t) a.addressCash):=(Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add l (Growth.const 4))) (Growth.const 2)) (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) t) (Growth.mul (Growth.const 2) M)) addr) (Growth.const 10))) (Growth.const 3))
    exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul p (Growth.add pc (Growth.const 3)))) (Growth.add (Growth.const 2) (Growth.mul (Growth.const 3) (Growth.add M (Growth.const 5))))) (Growth.const 3))
  have S:Grow (fun a:A=>a.sharedReadFee):=by
    have sc:Grow (fun a:A=>slotCompare a.sweepSource.paint (a.sourceReg .M) a.addressCash a.addressCash):=(Growth.add (Growth.add addr (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) (Growth.add l (Growth.const 4))) (Growth.const 2)) (Growth.add (Growth.add (Growth.add (Growth.mul (Growth.const 2) M) (Growth.const 2)) addr) (Growth.const 3))) (Growth.const 3))) (Growth.const 3))
    exact (Growth.add (Growth.add (Growth.add (Growth.const 1) (Growth.mul s (Growth.add sc (Growth.const 3)))) (Growth.add (Growth.const 2) (Growth.mul (Growth.const 3) w))) (Growth.const 3))
  let e:=((((@Growth.const A sz 2).mul M).add (Growth.const 2)).add addr).add (Growth.const 3)
  have D:=(@growReportPortals h k).1
  exact ⟨P,S,e,((g_metricBill growM D.2 D.1).add (g_paintShelf growM l M t D.1 P D.2 e)).add (Growth.const 4)⟩
#print axioms growReportPortals
#print axioms growPaintPortals
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
