import KiwiLean.R412.SearchTerminalConstantGrowth


/-! Each staged arithmetic cap has a fixed exponent uniformly in
the input. The number of stages is host advice, not a numeric operand
drawn from the input. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem stage_growth {w k : α→ℕ} (hw : VisitGrowth s w) (hk : VisitGrowth s k) (t : ℕ) :
    VisitGrowth s (fun i=>stageW (w i) t) ∧ VisitGrowth s (fun i=>stageK (w i) (k i) t) := by
  induction t with
  | zero => exact ⟨hw,hk⟩
  | succ t ih =>
    have W := ih.1
    have K := ih.2
    have H : VisitGrowth s (fun i=>growW (stageW (w i) t)) := by
      dsimp only [growW]
      exact ((VisitGrowth.const 3).mul W).add (VisitGrowth.const 2)
    have G : VisitGrowth s (fun i=>growK (stageW (w i) t) (stageK (w i) (k i) t)) := by
      dsimp only [growK,terminalCompareBill,qUnit]
      meter_poly
    exact ⟨H.mono (fun i=>(stageW_succ (w i) t).le),G⟩

theorem pathWidth_growth {a b : α→ℕ} (ha : VisitGrowth s a) (hb : VisitGrowth s b) :
    VisitGrowth s (fun i=>pathWidth (a i) (b i)) := by
  dsimp only [pathWidth];meter_poly

theorem crowdedSum_growth {a b c d : α→ℕ} (ha : VisitGrowth s a) (hb : VisitGrowth s b)
    (hc : VisitGrowth s c) (hd : VisitGrowth s d) :
    VisitGrowth s (fun i=>crowdedSumBill (a i) (b i) (c i) (d i)) := by
  have P:=pathWidth_growth hb ha
  have E : VisitGrowth s (fun i=>qUnit (pathWidth (b i) (a i))) := by
    dsimp only [qUnit]
    exact (VisitGrowth.const 40000).mul ((P.add (VisitGrowth.const 2)).pow 3)
  have A : VisitGrowth s (fun i=>1+a i*(c i+d i+6)+(a i+1)*(a i+2)+3) := by
    meter_poly
  have B : VisitGrowth s (fun i=>2+a i*(2*a i+qUnit (pathWidth (b i) (a i))+6)) := by
    exact (VisitGrowth.const 2).add (ha.mul ((((VisitGrowth.const 2).mul ha).add E).add (VisitGrowth.const 6)))
  exact (A.add B).add (VisitGrowth.const 3)

#print axioms stage_growth
#print axioms pathWidth_growth
#print axioms crowdedSum_growth
end KiwiLean.R412.BitWork
