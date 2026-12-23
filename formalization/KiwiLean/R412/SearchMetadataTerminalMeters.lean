import KiwiLean.R412.SearchMetadataLookupBound
import KiwiLean.R412.SearchMetadataNumericFits
import KiwiLean.R412.SearchMetadataTestsGrowth
import KiwiLean.R412.SearchMetadataSlotBook
import KiwiLean.R412.SearchTerminalOrdinalReport
import KiwiLean.R412.SearchTerminalRateCost
import KiwiLean.R412.SearchTerminalFrozenChartCharges
import KiwiLean.R412.SearchTerminalConstantBudget
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 150000
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive BitWork ForestMeter
def fixBill (t:ℕ):=8*(t+1)^2+writeCost t t (1+t*(t+4)+3)
def terminalRangeBill (t:ℕ):=writeCost t t (cellCost t t t+4+2*t+5)
def normalizedCap (t:ℕ):=let g:=Snapshot.fetchFee t t; g+(3*t+7)+t+3+invBill t+3
def fixedInt (t:ℕ):=intTapeBill t 1
theorem terminalExtraGrowth {A:Type} {s:A→ℕ} (u:Growing s) :
    VisitGrowth s (fun a=>fixBill (u.read a)) ∧ VisitGrowth s (fun a=>terminalRangeBill (u.read a)) ∧
    VisitGrowth s (fun a=>normalizedCap (u.read a)) ∧ VisitGrowth s (fun a=>fixedInt (u.read a)) :=by
  let wr (k n C:Growing s):=(1+n*(C+4))+(4*n+1)*(k+1)+4
  let loc:=1+u*(u+4)+3
  let cell:=wr u u (loc+u+3)+loc+u+7
  let get:=(3*u+2)*(u+1)+u+3
  let inv (w:Growing s):=500*(w+2)^3+3
  exact ⟨(8*(u+1)^2+wr u u loc).bound,(wr u u (cell+4+2*u+5)).bound,
    (get+(3*u+7)+u+3+inv u+3).bound,(1+(1+u*(25*(u+3)+4))+inv (u+1)+3).bound⟩
def hostCharge (h:ℕ):=Finset.univ.sup (fun b:Shape h=>frozenCellBill (Fintype.card b.Nodes) (Fintype.card b.Cells) (Fintype.card b.Cells+1))
theorem hostCharge_le {h:ℕ} (b:Shape h):frozenCellBill (Fintype.card b.Nodes) (Fintype.card b.Cells) (Fintype.card b.Cells+1)≤hostCharge h:=
  Finset.le_sup (f:=fun a:Shape h=>frozenCellBill (Fintype.card a.Nodes) (Fintype.card a.Cells) (Fintype.card a.Cells+1)) (Finset.mem_univ _)
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
def headTally:=a.preflightHead.1.j+a.preflightHead.1.l+a.preflightHead.1.w+a.preflightHead.1.N+a.preflightHead.1.bits+a.preflightHead.2
def terminalSize:=a.lookupSize+a.scalarBudget+4096*a.headTally+finiteFlags h*(a.headTally+1)+2*(finiteFlags h*(a.headTally+1))*a.m+finiteFlags h+hostCharge h+70
theorem terminalSize_grows:Grow (fun a:PriceCase h k=>a.terminalSize):=by
  let hs:Growing (srcSize h k):=⟨fun a=>a.headTally,preflightHead_growth⟩
  let c (v:ℕ):Growing (srcSize h k):=⟨fun _=>v,VisitGrowth.const v⟩
  exact (growthOf lookupSize_grows+growthOf growScalarBudget+4096*hs+c (finiteFlags h)*(hs+1)+
    2*(c (finiteFlags h)*(hs+1))*growthOf growM+c (finiteFlags h)+c (hostCharge h)+70).bound
theorem terminal_components :
    a.lookupSize≤a.terminalSize ∧ a.scalarBudget+3≤a.terminalSize ∧ 4096*a.preflightHead.1.j+2≤a.terminalSize ∧
    a.preflightHead.1.l+3≤a.terminalSize ∧ finiteFlags h≤a.terminalSize ∧
    finiteFlags h*(a.preflightHead.1.l+1)≤a.terminalSize ∧ hostCharge h≤a.terminalSize ∧ 64≤a.terminalSize:=by
  have H:a.preflightHead.1.l+1≤a.headTally+1:=by unfold headTally;omega
  have J:=Nat.mul_le_mul_left (finiteFlags h) H
  dsimp only [terminalSize,headTally] at *;omega
def depthRegister (t:ℕ):=intTapeBill t (logPlusBill t+t+2)
theorem depthRegisterG {A:Type} {s:A→ℕ} (u:Growing s):VisitGrowth s (fun a=>depthRegister (u.read a)):=by
  let z:=u+1
  let tick:=2*z+1+(1+z*(2*4+4))+7
  let lg:=2*4+1+(2*z+4+z*tick)+4+z+3
  exact ((lg+u+2)+(1+u*(25*(u+3)+4))+(500*((u+1)+2)^3+3)+3).bound
def terminalTime:=Snapshot.fieldFee a.lookupSize+normalizedCap a.terminalSize+fixedInt a.terminalSize+depthRegister a.terminalSize+a.terminalSize+5
theorem terminalTime_grows:Grow (fun a:PriceCase h k=>a.terminalTime):=by
  have A:=terminalExtraGrowth (growthOf (@terminalSize_grows h k))
  exact (growthOf lookupFee_grows+growthOf A.2.2.1+growthOf A.2.2.2+growthOf (depthRegisterG (growthOf terminalSize_grows))+growthOf terminalSize_grows+5).bound
#print axioms terminalExtraGrowth
#print axioms terminalSize_grows
#print axioms terminalTime_grows
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
