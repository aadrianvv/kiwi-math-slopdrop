import KiwiLean.R412.SearchTapeChargedGateName
/-! Change a gate ledger by scalar register equalities; no substitution takes place below a dependent mask or LP row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork
variable {h k:ℕ} (a:PriceCase h k)
theorem gateLedgerNumbers (x names A M N T words s:ℕ)
    (hx:x=a.m) (hn:names=a.p.labels.length) (hb:a.w.rawWidth=a.sweepSource.bitHeader)
    (hA:A=a.sourceReg .A)(hM:M=a.sourceReg .M)(hN:N=a.sweepSource.levels)(hT:T=a.sourceReg .T)
    (hw:words=a.clockCells)(hs:s=a.yWidth):
    pageGameBill x names a.w.numCols a.charge.1.length a.w.numCols a.rowW a.w.rawWidth A M N T words
      (Classical.choose minCost_power) (a.cartRate N M s) (a.cartRate N M s)=a.chargedGate:=by
  dsimp only [chargedGate,layerBudget]
  rw [hx,hn,hb,hA,hM,hN,hT,hw,hs]
#print axioms gateLedgerNumbers
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
