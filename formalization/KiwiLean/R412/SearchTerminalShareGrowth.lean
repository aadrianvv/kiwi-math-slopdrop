import KiwiLean.R412.SearchTerminalStageGrowth
import KiwiLean.R412.SearchTerminalSharingCost
import KiwiLean.R412.SearchTerminalScriptShareUniform

/-! Polynomial growth of the complete chart sharing work for a fixed
host. The two chart dimensions in the final finite sum are fixed advice,
not exponents or a set of guesses growing with source size. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem growthFiniteSum {A : Type} (u : Finset A) (f : A→α→ℕ)
    (H : ∀ a∈u,VisitGrowth s (f a)) : VisitGrowth s (fun i=>∑ a∈u,f a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (VisitGrowth.const (r:=s) 0)
  | @insert a u ha ih =>
    have A:=H a (Finset.mem_insert_self _ _)
    have U:=ih (fun x hx=>H x (Finset.mem_insert_of_mem hx))
    exact (A.add U).mono (by intro i;rw [Finset.sum_insert ha])

theorem terminalCompare_growth {w : α→ℕ} (hw : VisitGrowth s w) :
    VisitGrowth s (fun i=>terminalCompareBill (w i)) := by
  dsimp only [terminalCompareBill,qUnit];meter_poly

theorem terminalShare_growth (f j : ℕ) {a k w L T : α→ℕ}
    (ha : VisitGrowth s a) (hk : VisitGrowth s k) (hw : VisitGrowth s w)
    (hL : VisitGrowth s L) (hT : VisitGrowth s T) :
    VisitGrowth s (fun i=>terminalShareBill f j (a i) (k i) (w i) (L i) (T i)) := by
  let BW:=fun i=>CutTape.baseW f (a i)
  let BK:=fun i=>CutTape.baseK f (a i) (k i)
  have BWg:VisitGrowth s BW:=(pathWidth_growth ha (VisitGrowth.const f)).add (VisitGrowth.const 3)
  have BK' : VisitGrowth s (fun i=>2*k i+2):=((VisitGrowth.const 2).mul hk).add (VisitGrowth.const 2)
  have BKg:VisitGrowth s BK:=(crowdedSum_growth (VisitGrowth.const f) ha hk BK').add (VisitGrowth.const 3)
  have S₄:=stage_growth BWg BKg 4
  have S₇:=stage_growth BWg BKg 7
  have S₈:=stage_growth BWg BKg 8
  let U:=fun i=>max (stageW (BW i) 7) (w i+1)
  have Ug:VisitGrowth s U:=ConstantCost.growthMax S₇.1 (hw.add (VisitGrowth.const 1))
  let V:=fun i=>max (stageW (BW i) 8) (a i+1)
  have Vg:VisitGrowth s V:=ConstantCost.growthMax S₈.1 (ha.add (VisitGrowth.const 1))
  have C₄:=terminalCompare_growth S₄.1
  have CV:=terminalCompare_growth Vg
  have C₁:VisitGrowth s (fun i=>1+j*((1+j*(2*stageK (BW i) (BK i) 4+terminalCompareBill (stageW (BW i) 4)+6))+3)):=by
    let h:=(((VisitGrowth.const 2).mul S₄.2).add C₄).add (VisitGrowth.const 6)
    exact (VisitGrowth.const 1).add ((VisitGrowth.const j).mul (((VisitGrowth.const 1).add ((VisitGrowth.const j).mul h)).add (VisitGrowth.const 3)))
  have C₂:VisitGrowth s (fun i=>stageK (BW i) (BK i) 8+k i+2*terminalCompareBill (V i)+4):=
    ((S₈.2.add hk).add ((VisitGrowth.const 2).mul CV)).add (VisitGrowth.const 4)
  have Own:VisitGrowth s (fun i=>CutTape.ownsBill f j (a i) (k i)):=(C₁.add C₂).add (VisitGrowth.const 3)
  have SlotW:VisitGrowth s (fun i=>CutTape.slotWidth f (a i) (w i)):=
    ((VisitGrowth.const 3).mul Ug).add (VisitGrowth.const 3)
  have inv:VisitGrowth s (fun i=>invBill (w i)):=((VisitGrowth.const 500).mul ((hw.add (VisitGrowth.const 2)).pow 3)).add (VisitGrowth.const 3)
  have q:VisitGrowth s (fun i=>qUnit (U i)):=(VisitGrowth.const 40000).mul ((Ug.add (VisitGrowth.const 2)).pow 3)
  have square:VisitGrowth s (fun i=>200*(3*U i+3)^2):=
    (VisitGrowth.const 200).mul ((((VisitGrowth.const 3).mul Ug).add (VisitGrowth.const 3)).pow 2)
  have SlotK:VisitGrowth s (fun i=>CutTape.slotBill f (a i) (k i) (w i) (L i)):=
    ((((S₇.2.add hL).add inv).add q).add square).add (VisitGrowth.const 5)
  have compare:=terminalCompare_growth (SlotW.add (VisitGrowth.const 1))
  have signed:VisitGrowth s (fun i=>signedEqual_bill (CutTape.slotWidth f (a i) (w i))
      (CutTape.slotBill f (a i) (k i) (w i) (L i))):=
    (((VisitGrowth.const 2).mul SlotK).add ((VisitGrowth.const 2).mul compare)).add (VisitGrowth.const 4)
  exact (((VisitGrowth.const 2).mul ((hT.add Own).add (VisitGrowth.const 3))).add signed).add (VisitGrowth.const 4)

theorem uniformShare_growth (f j : ℕ) {a k w L T : α→ℕ}
    (ha : VisitGrowth s a) (hk : VisitGrowth s k) (hw : VisitGrowth s w)
    (hL : VisitGrowth s L) (hT : VisitGrowth s T) :
    VisitGrowth s (fun i=>uniformShareBill f j (a i) (k i) (w i) (L i) (T i)) := by
  unfold uniformShareBill
  exact growthFiniteSum _ _ (fun p _=>terminalShare_growth p.1 p.2 ha hk hw hL hT)

#print axioms terminalShare_growth
#print axioms uniformShare_growth
end KiwiLean.R412.BitWork
