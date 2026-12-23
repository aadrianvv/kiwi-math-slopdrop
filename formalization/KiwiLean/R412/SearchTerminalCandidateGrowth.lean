import KiwiLean.R412.SearchTerminalGuardGrowth
import KiwiLean.R412.SearchTerminalScriptDisplayUniform
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
variable {α : Type} {s : α→ℕ}

theorem port_growth {e w k : α→ℕ} (he : VisitGrowth s e) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>portBill (e i) (w i) (k i)) := by
  have P:=stage_growth hw hk 2
  have C:=terminalCompare_growth P.1
  have A:VisitGrowth s (fun i=>1+e i*(k i+3)):=(VisitGrowth.const 1).add (he.mul (hk.add (VisitGrowth.const 3)))
  exact ((((((A.add hk).add P.2).add hk).add ((VisitGrowth.const 2).mul C)).add (VisitGrowth.const 4)).add (VisitGrowth.const 4))

theorem candidate_growth (f j : ℕ) {e a k w L : α→ℕ}
    (he : VisitGrowth s e) (ha : VisitGrowth s a) (hk : VisitGrowth s k) (hw : VisitGrowth s w) (hL : VisitGrowth s L) :
    VisitGrowth s (fun i=>candidateBill 0 f j (e i) (a i) (k i) (w i) (L i)) := by
  have SH:=terminalShare_growth f j ha hk hw hL (VisitGrowth.const 0)
  have O:VisitGrowth s (fun i=>CutTape.ownsBill f j (a i) (k i)):=SH.mono (by intro i;unfold terminalShareBill;omega)
  have BW:VisitGrowth s (fun i=>CutTape.baseW f (a i)):=(pathWidth_growth ha (VisitGrowth.const f)).add (VisitGrowth.const 3)
  have J:VisitGrowth s (fun i=>2*k i+2):=((VisitGrowth.const 2).mul hk).add (VisitGrowth.const 2)
  have BK:VisitGrowth s (fun i=>CutTape.baseK f (a i) (k i)):=
    (crowdedSum_growth (VisitGrowth.const f) ha hk J).add (VisitGrowth.const 3)
  have S₇:=stage_growth BW BK 7
  have U:VisitGrowth s (fun i=>max (stageW (CutTape.baseW f (a i)) 7) (w i)+3):=
    (ConstantCost.growthMax S₇.1 hw).add (VisitGrowth.const 3)
  have T:=ConstantCost.growthMax S₇.2 hL
  exact (((hL.add O).add S₇.2).add (port_growth he U T)).add (VisitGrowth.const 5)

theorem candidateUniform_growth (f j : ℕ) {e a k w L : α→ℕ}
    (he : VisitGrowth s e) (ha : VisitGrowth s a) (hk : VisitGrowth s k) (hw : VisitGrowth s w) (hL : VisitGrowth s L) :
    VisitGrowth s (fun i=>uniformCandidateBill f j (e i) (a i) (k i) (w i) (L i)) := by
  unfold uniformCandidateBill
  exact growthFiniteSum _ _ (fun p _=>candidate_growth p.1 p.2 he ha hk hw hL)

theorem candidateWidth_growth (f : ℕ) {a : α→ℕ} (ha : VisitGrowth s a) :
    VisitGrowth s (fun i=>uniformCandidateWidth f (a i)) := by
  unfold uniformCandidateWidth
  exact growthFiniteSum _ _ (fun p _=>(stage_growth ((pathWidth_growth ha (VisitGrowth.const p)).add (VisitGrowth.const 3))
    (VisitGrowth.const 0) 7).1)

theorem localSignal_growth {w k : α→ℕ} (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>localSignalWidth (w i)) ∧ VisitGrowth s (fun i=>localSignalCost (w i) (k i)) := by
  have P:=stage_growth hw (((VisitGrowth.const 2).mul hk).add (VisitGrowth.const 2)) 4
  have Q:=stage_growth hw hk 1
  exact ⟨(ConstantCost.growthMax P.1 Q.1).add (VisitGrowth.const 3),(ConstantCost.growthMax P.2 Q.2).add hk⟩

#print axioms candidateUniform_growth
#print axioms localSignal_growth
end KiwiLean.R412.BitWork
