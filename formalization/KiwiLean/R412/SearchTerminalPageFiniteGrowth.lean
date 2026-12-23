import KiwiLean.R412.SearchTerminalPageGrowth
import KiwiLean.R412.SearchTerminalFiniteGrowth
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}
theorem page_budget_finite_growth {β : Type} [Fintype β] (tag : α→β) (fc nodes cap : β→ℕ)
    {a ne e h l M slots w W T B D F U Z aux t f y n rows picks tests : α→ℕ}
    (ha : VisitGrowth s a) (hne : VisitGrowth s ne) (he : VisitGrowth s e)
    (hh : VisitGrowth s h) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hslots : VisitGrowth s slots) (hw : VisitGrowth s w)
    (hW : VisitGrowth s W) (hT : VisitGrowth s T) (hB : VisitGrowth s B)
    (hD : VisitGrowth s D) (hF : VisitGrowth s F) (hU : VisitGrowth s U)
    (hZ : VisitGrowth s Z) (haux : VisitGrowth s aux) (ht : VisitGrowth s t)
    (hf : VisitGrowth s f) (hy : VisitGrowth s y) (hn : VisitGrowth s n)
    (hr : VisitGrowth s rows) (hp : VisitGrowth s picks) (hTests : VisitGrowth s tests) :
    let j:=fun i=>fc (tag i)+1
    let C:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.C
    let Bnd:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.B
    let Lim:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.L
    let Vg:=fun i=>W i+(C i).1+(Bnd i).1+(Lim i).1+uniformWeightW (h i) (W i)+uniformPriceW (W i)+l i+M i+6
    let Ug:=fun i=>T i+uniformWeightK (ne i) (h i) (W i) (T i)+uniformPriceCost (fc (tag i)) (a i) (w i) (W i) (T i)
    let Sg:=fun i=>uniformShareBill (fc (tag i)) (j i) (chartFullWidth (Vg i) (l i) (M i) (slots i)+1)
        (chartFullCost (T i) (Vg i) (ne i) (e i) (l i) (M i) (slots i))
        (Vg i) (T i) (chartShieldBill (ne i) (Vg i) (T i))+(3*a i+1)*(w i+1)+7
    let Q:=fun i=>(C i).2+(Bnd i).2+(Lim i).2+(1+l i*(qUnit (l i+3)+4))+intTapeBill (M i) 1+T i+invBill (W i)
    let G:=fun i=>3*aux i+1+(nodes (tag i))+4+
      (terminalPermitBill (ne i) (a i) (fc (tag i)) (Vg i+1) (Vg i) (Ug i)+Q i+a i*(uniformPricesCost (fc (tag i)) (a i) (w i) (W i) (T i)+2))+
      (1+a i*((1+ne i*(crowdedOneBill (ne i) (Vg i+1) (Ug i) (Sg i) (Vg i)+3))+3)+Q i)
    let Uo:=fun i=>screenWidth (fc (tag i)) (W i) (l i) (M i) (slots i)
    let To:=fun i=>localSignalCost (W i) (T i)+1
    let Co:=fun i=>screenCandidateBill (fc (tag i)) (j i) (e i) (W i) (T i) (ne i) (l i) (M i) (slots i) (cap (tag i)) (w i)
    let Fo:=fun i=>screenDataBill (cap (tag i)) (w i) (W i) (T i)
    let sc:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.U
    let Vo:=fun i=>max (stageW (Uo i) 2) (sc i).1+6
    let Lo:=fun i=>max (displayBill (e i) (Uo i) (To i) (1+picks i*(Co i+2)+tests i*(Fo i+2)+5)) (sc i).2
    let Korder:=fun i=>finishLookupBill (e i) (f i) (y i) (n i) (w i)+laneBill (ne i) (ne i) (ne i) (Vo i) (Lo i) (D i)+Lo i+4
    VisitGrowth s (fun i=>F i+U i+Z i+publishDenseBill (ne i) (t i) (e i) (f i) (y i) (n i) (w i)
      (rows i) (ne i*ne i) (Korder i) (n i) (B i) (D i) (G i)+9) := by
  dsimp only
  apply VisitGrowth.finite_partition tag
  intro b
  let v : {i:α//tag i=b}→α := Subtype.val
  have E (i:{i:α//tag i=b}):tag i.1=b:=i.2
  have P:=page_budget_growth (fc b) (nodes b) (cap b) (ha.pull v) (hne.pull v)
    (he.pull v) (hh.pull v) (hl.pull v) (hM.pull v) (hslots.pull v) (hw.pull v)
    (hW.pull v) (hT.pull v) (hB.pull v) (hD.pull v) (hF.pull v) (hU.pull v)
    (hZ.pull v) (haux.pull v) (ht.pull v) (hf.pull v) (hy.pull v) (hn.pull v)
    (hr.pull v) (hp.pull v) (hTests.pull v)
  dsimp only at P
  simpa only [v,E] using P
#print axioms page_budget_finite_growth
end KiwiLean.R412.BitWork
