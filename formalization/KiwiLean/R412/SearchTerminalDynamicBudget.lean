import KiwiLean.R412.SearchTapeFeePortals
import KiwiLean.R412.SearchTerminalDrawGrowth

/-! Common dynamic envelope for the real terminal's retained quantities.
All bounds depend only on the accepted source row, never on a winning
random seed or the chosen LP point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open BitWork ReportPrice
variable {h k:ℕ}
local notation "A" => PriceCase h k

abbrev terminalDynW (a:A):=a.savedDist.width+a.savedScore.width+a.savedAmp.width+a.savedLong.width+2
abbrev terminalReportFee (a:A):=
  2*ordinalFetchFee a.m a.d+ordinalFetchFee a.sweepSource.edges a.d+
    a.savedDist.fee+bankScoreFee a.sweepSource.edges a.m a.addressCash+bankLengthFee a.sweepSource.edges a.addressCash+
    (2*a.savedAmp.width+3)+(2*a.savedLong.width+3)+
    invBill a.savedDist.width+invBill (a.savedScore.width+1)+invBill a.savedAmp.width+invBill a.savedLong.width+12
abbrev terminalPaintFee (a:A):=
  ordinalFetchFee a.m a.d+
    (1+(a.sweepSource.paint+4)*(2*(a.sweepSource.paint+4)+2+3)+
     (1+(a.sourceReg .M*a.m)*(a.colourKeyFee+3))+3)+ordinalLocateFee a.m a.d+3
abbrev terminalDrawFee (a:A):=
  ordinalFetchFee a.slotCells a.d+a.sharedReadFee+3+
    (a.m+2)*slotMapTime a.slotCells a.sweepSource.edges a.m a.d+3
abbrev terminalDynT (a:A):=a.terminalReportFee+a.terminalPaintFee+a.terminalDrawFee

theorem growTerminalDynamic:
    Grow (fun a:A=>a.terminalDynW) ∧ Grow (fun a:A=>a.terminalDynT) := by
  obtain ⟨dist,score,amp,lng,_,fs,fl⟩:=@growReportPortals h k
  obtain ⟨_,shared,colour,_⟩:=@growPaintPortals h k
  let c:=fun t:ℕ=>@VisitGrowth.const A (srcSize h k) t
  have ha:QueryCap.Grows (srcSize h k)
    (fun a:A=>⟨a.savedAmp.width,2*a.savedAmp.width+3⟩):=
    ⟨amp.1,((c 2).mul amp.1).add (c 3)⟩
  have hl:QueryCap.Grows (srcSize h k)
    (fun a:A=>⟨a.savedLong.width,2*a.savedLong.width+3⟩):=
    ⟨lng.1,((c 2).mul lng.1).add (c 3)⟩
  have R:=report_raw_growth (@growM h k) (@growEdges h k) (@growD h k) dist score ha hl fs fl
  have L:=(@growPaint h k).add (c 4)
  have N:=(@growReg h k .M).mul (@growM h k)
  have C:=((c 2).mul L).add (c 2)
  have P:=paint_raw_growth (@growM h k) (@growD h k) L N C colour
  have D:=terminal_draw_growth (@growSlotCells h k) (@growEdges h k) (@growM h k) (@growD h k) shared
  exact ⟨R.1,(R.2.add P).add D⟩

#print axioms growTerminalDynamic
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
