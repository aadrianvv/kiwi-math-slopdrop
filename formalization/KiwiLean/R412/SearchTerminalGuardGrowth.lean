import KiwiLean.R412.SearchTerminalChartGrowth
import KiwiLean.R412.SearchTerminalPermitGrowth
import KiwiLean.R412.SearchTerminalFullDeskBudget

/-! The exact full desk guard budget is polynomial in the raw input
dimensions and read fees, uniformly over every candidate (and every
failed guard). The expanded test count is variable; only actual fixed
host chart edge/vertex dimensions are constants. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem band_growth {n w k : α→ℕ} (hn : VisitGrowth s n) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>labelBandBill (n i) (w i) (k i)) := by
  have C:=terminalCompare_growth hw
  have Q:=qu_growth hw
  have C' := terminalCompare_growth (((VisitGrowth.const 3).mul hw).add (VisitGrowth.const 1))
  have D:VisitGrowth s (fun i=>diameterBill (n i) (w i) (k i)) :=
    (VisitGrowth.const 1).add ((hn.mul hn).mul ((((VisitGrowth.const 3).mul hk).add C).add (VisitGrowth.const 6)))
  have P:VisitGrowth s (fun i=>k i+diameterBill (n i) (w i) (k i)+terminalCompareBill (w i)+3):=
    ((hk.add D).add C).add (VisitGrowth.const 3)
  have R:VisitGrowth s (fun i=>k i+qUnit (w i)+4+diameterBill (n i) (w i) (k i)+terminalCompareBill (3*w i+1)+3):=
    ((((hk.add Q).add (VisitGrowth.const 4)).add D).add C').add (VisitGrowth.const 3)
  exact ((((P.add R).add ((VisitGrowth.const 2).mul hk)).add hn).add (VisitGrowth.const 5))

theorem shield_growth {n w k : α→ℕ} (hn : VisitGrowth s n) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>chartShieldBill (n i) (w i) (k i)) := by
  have Q:=qu_growth hw
  have C:=terminalCompare_growth (((VisitGrowth.const 3).mul hw).add (VisitGrowth.const 1))
  have P:VisitGrowth s (fun i=>shieldPairBill (w i) (k i)):=
    ((((VisitGrowth.const 3).mul hk).add Q).add C).add (VisitGrowth.const 5)
  have R:VisitGrowth s (fun i=>1+n i*(shieldPairBill (w i) (k i)+3)):=
    (VisitGrowth.const 1).add (hn.mul (P.add (VisitGrowth.const 3)))
  exact (((hk.add ((VisitGrowth.const 1).add (hn.mul ((hk.add R).add (VisitGrowth.const 6))))).add
      (VisitGrowth.const 3)).add hk).add (VisitGrowth.const 3)

theorem crowd_growth {n p K L W : α→ℕ} (hn : VisitGrowth s n) (hp : VisitGrowth s p)
    (hK : VisitGrowth s K) (hL : VisitGrowth s L) (hW : VisitGrowth s W) :
    VisitGrowth s (fun i=>crowdedOneBill (n i) (p i) (K i) (L i) (W i)) :=
  ((crowdedSum_growth hn hp hK hL).add
    (terminalCompare_growth (ConstantCost.growthMax hW (pathWidth_growth hp hn)))).add (VisitGrowth.const 3)

theorem guard_budget_growth (f j : ℕ) {n a e h l M slots cap w W T : α→ℕ}
    (hn : VisitGrowth s n) (ha : VisitGrowth s a) (he : VisitGrowth s e) (hh : VisitGrowth s h)
    (hl : VisitGrowth s l) (hM : VisitGrowth s M) (hslots : VisitGrowth s slots) (hcap : VisitGrowth s cap)
    (hw : VisitGrowth s w) (hW : VisitGrowth s W) (hT : VisitGrowth s T) :
    let C:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.C
    let Bnd:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.B
    let Lim:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.L
    let V:=fun i=>W i+(C i).1+(Bnd i).1+(Lim i).1+uniformWeightW (h i) (W i)+uniformPriceW (W i)+l i+M i+6
    let U:=fun i=>T i+uniformWeightK (n i) (h i) (W i) (T i)+uniformPriceCost f (cap i) (w i) (W i) (T i)
    let S:=fun i=>uniformShareBill f j (chartFullWidth (V i) (l i) (M i) (slots i)+1)
        (chartFullCost (T i) (V i) (n i) (e i) (l i) (M i) (slots i))
        (V i) (T i) (chartShieldBill (n i) (V i) (T i))+(3*cap i+1)*(w i+1)+7
    let Q:=fun i=>(C i).2+(Bnd i).2+(Lim i).2+(1+l i*(qUnit (l i+3)+4))+intTapeBill (M i) 1+T i+invBill (W i)
    VisitGrowth s (fun i=>terminalPermitBill (n i) (a i) f (V i+1) (V i) (U i)+Q i+
      a i*(uniformPricesCost f (cap i) (w i) (W i) (T i)+2)) ∧
    VisitGrowth s (fun i=>1+a i*((1+n i*(crowdedOneBill (n i) (V i+1) (U i) (S i) (V i)+3))+3)+Q i) := by
  dsimp only
  let C:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.C
  let Bnd:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.B
  let Lim:=fun i=>ConstantCost.limits (W i) (T i) ConstantCost.L
  let V:=fun i=>W i+(C i).1+(Bnd i).1+(Lim i).1+uniformWeightW (h i) (W i)+uniformPriceW (W i)+l i+M i+6
  let U:=fun i=>T i+uniformWeightK (n i) (h i) (W i) (T i)+uniformPriceCost f (cap i) (w i) (W i) (T i)
  let S:=fun i=>uniformShareBill f j (chartFullWidth (V i) (l i) (M i) (slots i)+1)
        (chartFullCost (T i) (V i) (n i) (e i) (l i) (M i) (slots i))
        (V i) (T i) (chartShieldBill (n i) (V i) (T i))+(3*cap i+1)*(w i+1)+7
  let Q:=fun i=>(C i).2+(Bnd i).2+(Lim i).2+(1+l i*(qUnit (l i+3)+4))+intTapeBill (M i) 1+T i+invBill (W i)
  have GC:=ConstantCost.limits_growth ConstantCost.C hW hT
  have GB:=ConstantCost.limits_growth ConstantCost.B hW hT
  have gLim:=ConstantCost.limits_growth ConstantCost.L hW hT
  have WW:VisitGrowth s (fun i=>uniformWeightW (h i) (W i)):=pathWidth_growth (hW.add (VisitGrowth.const 1)) hh
  have WK:VisitGrowth s (fun i=>uniformWeightK (n i) (h i) (W i) (T i)):=
    crowdedSum_growth hh (hW.add (VisitGrowth.const 1)) hT (band_growth hn hW hT)
  have PC:=stage_growth hW (((VisitGrowth.const 2).mul hT).add (VisitGrowth.const 2)) 5
  have Pfee:VisitGrowth s (fun i=>(3*cap i+1)*(w i+1)):=
    (((VisitGrowth.const 3).mul hcap).add (VisitGrowth.const 1)).mul (hw.add (VisitGrowth.const 1))
  have Prices:VisitGrowth s (fun i=>uniformPricesCost f (cap i) (w i) (W i) (T i)):=
    (((Pfee.add (VisitGrowth.const 4)).add ((VisitGrowth.const f).mul PC.2)).add (VisitGrowth.const (2*f))).add (VisitGrowth.const 3)
  have Price:VisitGrowth s (fun i=>uniformPriceCost f (cap i) (w i) (W i) (T i)):=
    ((((PC.2.add Pfee).add (VisitGrowth.const 4)).add ((VisitGrowth.const f).mul PC.2)).add (VisitGrowth.const (4*f))).add (VisitGrowth.const 6)
  have VG:VisitGrowth s V:=((((((((hW.add GC.1).add GB.1).add gLim.1).add WW).add PC.1).add hl).add hM).add (VisitGrowth.const 6))
  have UG:VisitGrowth s U:=(hT.add WK).add Price
  have Ch:=chartFull_growth hn he hl hM hslots VG hT
  have SG:VisitGrowth s S:=((uniformShare_growth f j (Ch.1.add (VisitGrowth.const 1)) Ch.2 VG hT (shield_growth hn VG hT)).add Pfee).add (VisitGrowth.const 7)
  have powG:VisitGrowth s (fun i=>1+l i*(qUnit (l i+3)+4)):=
    (VisitGrowth.const 1).add (hl.mul ((qu_growth (hl.add (VisitGrowth.const 3))).add (VisitGrowth.const 4)))
  have QG:VisitGrowth s Q:=(((((GC.2.add GB.2).add gLim.2).add powG).add (intTape_growth hM (VisitGrowth.const 1))).add hT).add (inv_growth hW)
  have PG:=permit_growth hn ha (VisitGrowth.const f) (VG.add (VisitGrowth.const 1)) VG UG
  have CG:=crowd_growth hn (VG.add (VisitGrowth.const 1)) UG SG VG
  change VisitGrowth s (fun i=>terminalPermitBill (n i) (a i) f (V i+1) (V i) (U i)+Q i+
    a i*(uniformPricesCost f (cap i) (w i) (W i) (T i)+2)) ∧
    VisitGrowth s (fun i=>1+a i*((1+n i*(crowdedOneBill (n i) (V i+1) (U i) (S i) (V i)+3))+3)+Q i)
  exact ⟨(PG.add QG).add (ha.mul (Prices.add (VisitGrowth.const 2))),
    ((VisitGrowth.const 1).add (ha.mul (((VisitGrowth.const 1).add (hn.mul (CG.add (VisitGrowth.const 3)))).add (VisitGrowth.const 3)))).add QG⟩

#print axioms guard_budget_growth
end KiwiLean.R412.BitWork
