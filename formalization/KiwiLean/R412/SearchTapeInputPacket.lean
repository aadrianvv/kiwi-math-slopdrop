import KiwiLean.R412.SearchStaticClockExtraction
import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchTapeSupplyRows
import KiwiLean.R412.SearchTapeReportStore
import KiwiLean.R412.SearchTapeCarrierNames

/-! Read the actual binary packet and all input registers without running or importing the optimizer. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E O:Type} {H:Diagram V E}
    {z:SerialCell h (Fin n)} {scr:z.2.key.Script}
namespace PageMeta
variable (p:PageMeta H z scr)
abbrev source:= (readSupplyRegisters p).1.1
abbrev regs:= (readSupplyRegisters p).1.2
abbrev xType:=z.2.key.Points (X:=Fin n)
theorem columnsRead:p.source.cols=p.img.col.length :=
  congrArg SweepSource.cols (sourceScan_fields p)
theorem outerRead:p.regs.outer=outer p.img.col.length p.regs.cut:=by
  let a:=p.source
  have K:=a.registers_exact
  change a.registers.1.outer=outer p.img.col.length a.registers.1.cut
  exact K.2.2.1.trans (congrArg₂ outer p.columnsRead K.1.symm)
abbrev PageSupply:=SupplySheet (xType (z:=z)) z.2.key.Cells
  (outer p.img.col.length p.regs.cut) p.regs.M p.img.degreeMax p.source.paint p.regs.attempts p.regs.paintTries
abbrev PaperSubmit (O:Type):=p.PageSupply→ReportStore (xType (z:=z)) z.2.key.Cells→
  List (Fin (p.source.paint+4)×SplitRows (xType (z:=z)) p.regs.M)→Guarded O×ℕ

def receiveReal (word:Word):p.PageSupply×ℕ:=
  let b:=readSupplyRegisters p
  let src:=b.1.1;let r:=b.1.2
  let book:=p.img.ordinals p.keys
  let got:=receiveSheet p.img.points book.1.es.data r.outer r.M p.img.degreeMax src.paint
    src.window r.attempts r.paintTries word
  let words:=cast (congrArg (fun R:ℕ=>SupplySheet (xType (z:=z)) z.2.key.Cells R p.regs.M
    p.img.degreeMax p.source.paint p.regs.attempts p.regs.paintTries) p.outerRead) got.1.1
  (words,got.2+(unaryAdd p.img.degreeMax 0).2+book.2+b.2+6)
theorem receiveReal_fee (word:Word):
    (p.receiveReal word).2≤
      supplyParseBill p.img.points.length (p.img.ordinals p.keys).1.es.data.length p.regs.outer p.regs.M
        p.img.degreeMax p.source.paint p.source.window p.regs.attempts p.regs.paintTries+
      (2*p.img.degreeMax+1)+(p.img.ordinals p.keys).2+(readSupplyRegisters p).2+6:=by
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (receiveSheet_fee _ _ _ _ _ _ _ _ _ _) (unaryAdd_val p.img.degreeMax 0).2.le) _) _) 6

#print axioms outerRead
#print axioms receiveReal_fee
end PageMeta
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
