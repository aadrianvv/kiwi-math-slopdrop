import KiwiLean.R412.SearchTerminalPageUniform
import KiwiLean.R412.SearchTerminalPageFiniteGrowth

/-! A single named circuit for the exact terminal bound. This is data for
the proof's certificate, not an oracle consulted by the runtime. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter

structure PageBill where
  fc : ℕ
  nodes : ℕ
  cap : ℕ
  a : ℕ
  ne : ℕ
  e : ℕ
  h : ℕ
  l : ℕ
  M : ℕ
  slots : ℕ
  w : ℕ
  W : ℕ
  T : ℕ
  B : ℕ
  D : ℕ
  F : ℕ
  U : ℕ
  Z : ℕ
  aux : ℕ
  t : ℕ
  f : ℕ
  y : ℕ
  n : ℕ
  rows : ℕ
  picks : ℕ
  tests : ℕ

namespace PageBill
def cost (p:PageBill):ℕ :=
  let j:=p.fc+1
  let C:=ConstantCost.limits p.W p.T ConstantCost.C
  let Bnd:=ConstantCost.limits p.W p.T ConstantCost.B
  let Lim:=ConstantCost.limits p.W p.T ConstantCost.L
  let Vg:=p.W+C.1+Bnd.1+Lim.1+uniformWeightW p.h p.W+uniformPriceW p.W+p.l+p.M+6
  let Ug:=p.T+uniformWeightK p.ne p.h p.W p.T+uniformPriceCost p.fc p.a p.w p.W p.T
  let Sg:=uniformShareBill p.fc j (chartFullWidth Vg p.l p.M p.slots+1) (chartFullCost p.T Vg p.ne p.e p.l p.M p.slots)
      Vg p.T (chartShieldBill p.ne Vg p.T)+(3*p.a+1)*(p.w+1)+7
  let Q:=C.2+Bnd.2+Lim.2+(1+p.l*(qUnit (p.l+3)+4))+intTapeBill p.M 1+p.T+invBill p.W
  let G:=3*p.aux+1+p.nodes+4+
    (terminalPermitBill p.ne p.a p.fc (Vg+1) Vg Ug+Q+p.a*(uniformPricesCost p.fc p.a p.w p.W p.T+2))+
    (1+p.a*((1+p.ne*(crowdedOneBill p.ne (Vg+1) Ug Sg Vg+3))+3)+Q)
  let Uo:=screenWidth p.fc p.W p.l p.M p.slots
  let To:=localSignalCost p.W p.T+1
  let Co:=screenCandidateBill p.fc j p.e p.W p.T p.ne p.l p.M p.slots p.cap p.w
  let Fo:=screenDataBill p.cap p.w p.W p.T
  let sc:=ConstantCost.limits p.W p.T ConstantCost.U
  let Vo:=max (stageW Uo 2) sc.1+6
  let Lo:=max (displayBill p.e Uo To (1+p.picks*(Co+2)+p.tests*(Fo+2)+5)) sc.2
  let Korder:=finishLookupBill p.e p.f p.y p.n p.w+laneBill p.ne p.ne p.ne Vo Lo p.D+Lo+4
  p.F+p.U+p.Z+publishDenseBill p.ne p.t p.e p.f p.y p.n p.w p.rows (p.ne*p.ne) Korder p.n p.B p.D G+9

variable {α β:Type} [Fintype β] {s:α→ℕ}
theorem grows (p:α→PageBill) (tag:α→β) (fc nodes cap:β→ℕ)
    (Fc:∀i,(p i).fc=fc (tag i)) (Nodes:∀i,(p i).nodes=nodes (tag i)) (Cap:∀i,(p i).cap=cap (tag i))
    (ha:VisitGrowth s (fun i=>(p i).a))
    (hne:VisitGrowth s (fun i=>(p i).ne)) (he:VisitGrowth s (fun i=>(p i).e))
    (hh:VisitGrowth s (fun i=>(p i).h)) (hl:VisitGrowth s (fun i=>(p i).l))
    (hM:VisitGrowth s (fun i=>(p i).M)) (hslots:VisitGrowth s (fun i=>(p i).slots))
    (hw:VisitGrowth s (fun i=>(p i).w)) (hW:VisitGrowth s (fun i=>(p i).W))
    (hT:VisitGrowth s (fun i=>(p i).T)) (hB:VisitGrowth s (fun i=>(p i).B))
    (hD:VisitGrowth s (fun i=>(p i).D)) (hF:VisitGrowth s (fun i=>(p i).F))
    (hU:VisitGrowth s (fun i=>(p i).U)) (hZ:VisitGrowth s (fun i=>(p i).Z))
    (haux:VisitGrowth s (fun i=>(p i).aux)) (ht:VisitGrowth s (fun i=>(p i).t))
    (hf:VisitGrowth s (fun i=>(p i).f)) (hy:VisitGrowth s (fun i=>(p i).y))
    (hn:VisitGrowth s (fun i=>(p i).n)) (hr:VisitGrowth s (fun i=>(p i).rows))
    (hp:VisitGrowth s (fun i=>(p i).picks)) (hTests:VisitGrowth s (fun i=>(p i).tests)) :
    VisitGrowth s (fun i=>(p i).cost) := by
  dsimp only [cost]
  simp only [Fc,Nodes,Cap]
  exact page_budget_finite_growth tag fc nodes cap ha hne he hh hl hM hslots hw hW hT hB hD hF hU hZ haux ht hf hy hn hr hp hTests
#print axioms grows
end PageBill
end KiwiLean.R412.BitWork
