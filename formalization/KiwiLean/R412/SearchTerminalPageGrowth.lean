import KiwiLean.R412.SearchTerminalGuardGrowth
import KiwiLean.R412.SearchTerminalOrderGrowth
import KiwiLean.R412.SearchMetadataPublishGrowth
import KiwiLean.R412.SearchMetadataFinishArrays

/-! Composition of the exact polynomial circuit of the physical terminal
publisher, including the guard, every label-order query, all dense lookup
overheads, and setup. The only constant dimensions are fixed-host cells
and nodes; all emitted sizes and raw tape/word fees may vary. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem page_budget_growth (fc nodes cap : ℕ)
    {a ne e h l M slots w W T B D F U Z aux t f y n rows picks tests : α→ℕ}
    (ha : VisitGrowth s a) (hne : VisitGrowth s ne) (he : VisitGrowth s e)
    (hh : VisitGrowth s h) (hl : VisitGrowth s l) (hM : VisitGrowth s M)
    (hslots : VisitGrowth s slots) (hw : VisitGrowth s w)
    (hW : VisitGrowth s W) (hT : VisitGrowth s T) (hB : VisitGrowth s B)
    (hD : VisitGrowth s D) (hF : VisitGrowth s F) (hU : VisitGrowth s U)
    (hZ : VisitGrowth s Z) (haux : VisitGrowth s aux) (ht : VisitGrowth s t)
    (hf : VisitGrowth s f) (hy : VisitGrowth s y) (hn : VisitGrowth s n)
    (hr : VisitGrowth s rows) (hp : VisitGrowth s picks) (hTests : VisitGrowth s tests) :
    let j:=fc+1
    let C:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.C
    let Bnd:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.B
    let Lim:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.L
    let Vg:=fun i=>W i+(C i).1+(Bnd i).1+(Lim i).1+uniformWeightW (h i) (W i)+uniformPriceW (W i)+l i+M i+6
    let Ug:=fun i=>T i+uniformWeightK (ne i) (h i) (W i) (T i)+uniformPriceCost fc (a i) (w i) (W i) (T i)
    let Sg:=fun i=>uniformShareBill fc j (chartFullWidth (Vg i) (l i) (M i) (slots i)+1)
        (chartFullCost (T i) (Vg i) (ne i) (e i) (l i) (M i) (slots i))
        (Vg i) (T i) (chartShieldBill (ne i) (Vg i) (T i))+(3*a i+1)*(w i+1)+7
    let Q:=fun i=>(C i).2+(Bnd i).2+(Lim i).2+(1+l i*(qUnit (l i+3)+4))+intTapeBill (M i) 1+T i+invBill (W i)
    let G:=fun i=>3*aux i+1+nodes+4+
      (terminalPermitBill (ne i) (a i) fc (Vg i+1) (Vg i) (Ug i)+Q i+a i*(uniformPricesCost fc (a i) (w i) (W i) (T i)+2))+
      (1+a i*((1+ne i*(crowdedOneBill (ne i) (Vg i+1) (Ug i) (Sg i) (Vg i)+3))+3)+Q i)
    let Uo:=fun i=>screenWidth fc (W i) (l i) (M i) (slots i)
    let To:=fun i=>localSignalCost (W i) (T i)+1
    let Co:=fun i=>screenCandidateBill fc j (e i) (W i) (T i) (ne i) (l i) (M i) (slots i) cap (w i)
    let Fo:=fun i=>screenDataBill cap (w i) (W i) (T i)
    let sc:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.U
    let Vo:=fun i=>max (stageW (Uo i) 2) (sc i).1+6
    let Lo:=fun i=>max (displayBill (e i) (Uo i) (To i) (1+picks i*(Co i+2)+tests i*(Fo i+2)+5)) (sc i).2
    let Korder:=fun i=>finishLookupBill (e i) (f i) (y i) (n i) (w i)+laneBill (ne i) (ne i) (ne i) (Vo i) (Lo i) (D i)+Lo i+4
    VisitGrowth s (fun i=>F i+U i+Z i+publishDenseBill (ne i) (t i) (e i) (f i) (y i) (n i) (w i)
      (rows i) (ne i*ne i) (Korder i) (n i) (B i) (D i) (G i)+9) := by
  dsimp only
  have gg:=guard_budget_growth fc (fc+1) hne ha he hh hl hM hslots ha hw hW hT
  have ss:=ConstantCost.limits_growth ConstantCost.U hW hT
  have oo:=order_budget_growth fc (fc+1) hne he hl hM hslots (VisitGrowth.const cap)
    hw hW hT hD hne hp hTests ss.1 ss.2
  have gAux:VisitGrowth s (fun i=>3*aux i+1+nodes+4):=
    ((((VisitGrowth.const 3).mul haux).add (VisitGrowth.const 1)).add (VisitGrowth.const nodes)).add (VisitGrowth.const 4)
  have gGuard:=(gAux.add gg.1).add gg.2
  have gLookup:VisitGrowth s (fun i=>finishLookupBill (e i) (f i) (y i) (n i) (w i)):=by
    unfold finishLookupBill
    exact (((((VisitGrowth.const 3).mul (((he.add hf).add hy).add hn)).add (VisitGrowth.const 2)).mul
      (hw.add (VisitGrowth.const 1))).add hw).add (VisitGrowth.const 3)
  -- The order circuit's outer additions have the same polynomial degree,
  -- and rewriting associativity identifies the exact physical bill.
  have gOrder:=(gLookup.add oo).add (VisitGrowth.const 4)
  have gPublish:=growCharge_publication _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hne ht he hf hy hn hw hr (hne.mul hne) gOrder hn hB hD gGuard
  simpa only [Nat.add_assoc] using (((hF.add hU).add hZ).add gPublish).add (VisitGrowth.const 9)
#print axioms page_budget_growth
end KiwiLean.R412.BitWork
