import KiwiLean.R412.SearchTerminalStageGrowth
import KiwiLean.R412.SearchTerminalPermit

/-! Uniform polynomial across all candidate guards (including failed
ones), with the number of source vertices and test slots as inputs. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem qUnit_growth {w : α→ℕ} (hw : VisitGrowth s w) :
    VisitGrowth s (fun i=>qUnit (w i)) := by
  dsimp only [qUnit];meter_poly

theorem compare_growth {w : α→ℕ} (hw : VisitGrowth s w) :
    VisitGrowth s (fun i=>terminalCompareBill (w i)) := by
  have H:=qUnit_growth hw
  dsimp only [terminalCompareBill];meter_poly

theorem ball_growth {n a w k : α→ℕ}
    (hn : VisitGrowth s n) (ha : VisitGrowth s a) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>terminalBallBill (n i) (a i) (w i) (k i)) := by
  have C:=compare_growth hw
  have P:=qUnit_growth (pathWidth_growth ha hn)
  have A:VisitGrowth s (fun i=>terminalCellBill (w i) (k i)):=by
    dsimp only [terminalCellBill];meter_poly
  have B:VisitGrowth s (fun i=>1+n i*(terminalCellBill (w i) (k i)+3)+(n i+1)*(n i+2)+3):=
    (((VisitGrowth.const 1).add (hn.mul (A.add (VisitGrowth.const 3)))).add
        ((hn.add (VisitGrowth.const 1)).mul (hn.add (VisitGrowth.const 2)))).add (VisitGrowth.const 3)
  have D:VisitGrowth s (fun i=>2+n i*(2*n i+qUnit (pathWidth (a i) (n i))+6)):=by
    exact (VisitGrowth.const 2).add (hn.mul ((((VisitGrowth.const 2).mul hn).add P).add (VisitGrowth.const 6)))
  exact (B.add D).add (VisitGrowth.const 3)

theorem judge_growth {n a w k : α→ℕ}
    (hn : VisitGrowth s n) (ha : VisitGrowth s a) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>terminalJudgeBill (n i) (a i) (w i) (k i)) := by
  let U:=fun i=>max (w i) (pathWidth (a i) (n i))
  have GU:VisitGrowth s U:=ConstantCost.growthMax hw (pathWidth_growth ha hn)
  have C:=compare_growth hw
  have B:=ball_growth hn ha hw hk
  have H:=qUnit_growth GU
  have F:VisitGrowth s (fun i=>terminalCompareBill (3*U i+1)):=compare_growth (by meter_poly)
  change VisitGrowth s (fun i=>k i+terminalCompareBill (w i)+2+terminalBallBill (n i) (a i) (w i) (k i)+2*qUnit (U i)+terminalCompareBill (3*U i+1)+8)
  exact (((((((hk.add C).add (VisitGrowth.const 2)).add B).add ((VisitGrowth.const 2).mul H))).add F).add (VisitGrowth.const 8))

theorem permit_growth {n a e p w k : α→ℕ}
    (hn : VisitGrowth s n) (ha : VisitGrowth s a) (he : VisitGrowth s e) (hp : VisitGrowth s p)
    (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>terminalPermitBill (n i) (a i) (e i) (p i) (w i) (k i)) := by
  let U:=fun i=>100*(w i+1)
  let J:=fun i=>k i+terminalCompareBill (U i)+10
  let T:=fun i=>1+n i*(J i+3)
  let H:=fun i=>3*qUnit (U i)+15
  let G:=fun i=>2*J i+1+n i*(T i+3)+8
  let R:=fun i=>J i+(1+e i*(J i+3))+(1+n i*(2*J i+5))+(1+n i*(T i+3))+
    (1+n i*((1+n i*(terminalJudgeBill (n i) (p i) (w i) (k i)+3))+3))+H i+k i+qUnit (U i)+30
  have GU:VisitGrowth s U:=by unfold U;meter_poly
  have GC:=compare_growth GU
  have GQ:=qUnit_growth GU
  have GJ:VisitGrowth s J:=(hk.add GC).add (VisitGrowth.const 10)
  have GT:VisitGrowth s T:=(VisitGrowth.const 1).add (hn.mul (GJ.add (VisitGrowth.const 3)))
  have GH:VisitGrowth s H:=((VisitGrowth.const 3).mul GQ).add (VisitGrowth.const 15)
  have GG:VisitGrowth s G:=((((VisitGrowth.const 2).mul GJ).add (VisitGrowth.const 1)).add (hn.mul (GT.add (VisitGrowth.const 3)))).add (VisitGrowth.const 8)
  have GD:=judge_growth hn hp hw hk
  have GR:VisitGrowth s R:=by
    unfold R
    -- Named subexpressions avoid exponential reducible-expression search.
    have P₁:VisitGrowth s (fun i=>1+e i*(J i+3)):=(VisitGrowth.const 1).add (he.mul (GJ.add (VisitGrowth.const 3)))
    have P₂:VisitGrowth s (fun i=>1+n i*(2*J i+5)):=(VisitGrowth.const 1).add (hn.mul (((VisitGrowth.const 2).mul GJ).add (VisitGrowth.const 5)))
    have P₃:VisitGrowth s (fun i=>1+n i*(T i+3)):=(VisitGrowth.const 1).add (hn.mul (GT.add (VisitGrowth.const 3)))
    have P₄:VisitGrowth s (fun i=>1+n i*((1+n i*(terminalJudgeBill (n i) (p i) (w i) (k i)+3))+3)):=(VisitGrowth.const 1).add (hn.mul (((VisitGrowth.const 1).add (hn.mul (GD.add (VisitGrowth.const 3)))).add (VisitGrowth.const 3)))
    exact (((((((GJ.add P₁).add P₂).add P₃).add P₄).add GH).add hk).add GQ).add (VisitGrowth.const 30)
  change VisitGrowth s (fun i=>H i+G i+(1+a i*(R i+3))+20)
  exact (((GH.add GG).add ((VisitGrowth.const 1).add (ha.mul (GR.add (VisitGrowth.const 3))))).add (VisitGrowth.const 20))

#print axioms permit_growth
end KiwiLean.R412.BitWork
