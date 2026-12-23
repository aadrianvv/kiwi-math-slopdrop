import KiwiLean.R412.SearchTerminalScriptPermit
import KiwiLean.R412.SearchTerminalChartCutsCost

/-! Charge each actual stored price row, including empty and repeated
charts, and the complete ordinal retrieval. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {e a v f j cap : ℕ} {B : Type}

theorem chartPrices_work (box : FormBox (Fin e)) (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (W K : ℕ) (h : ∀ i,((cellCuts box.2.2.2 len amp longer).cost i).2≤K)
    (hw : ∀ i,((cellCuts box.2.2.2 len amp longer).cost i).1.width≤W) :
    (chartPrices box len amp longer).length=box.2.1 ∧
    ((chartPrices box len amp longer).map Prod.snd).sum≤box.2.1*K ∧
    ∀ q∈chartPrices box len amp longer,q.1.width≤W∧q.2≤K := by
  have H (r : List (Fin box.2.1)) :
      ((r.map (fun i=>((cellCuts box.2.2.2 len amp longer).cost i).2)).sum)≤r.length*K := by
    induction r with
    | nil=>simp
    | cons i r ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have h':=h i
      omega
  unfold chartPrices
  refine ⟨by simp,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,List.length_finRange] using H (List.finRange box.2.1)
  · intro q hq
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hq
    exact ⟨hw i,h i⟩

theorem storedPrices_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ)
    (h : ∀ t,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost t).2≤K)
    (hw : ∀ t,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost t).1.width≤W) :
    (storedPrices (panelTable scr) w i len amp longer).2≤(3*cap+1)*(w+1)+4+f*K+2*f+3 ∧
    ∀ q∈(storedPrices (panelTable scr) w i len amp longer).1,q.1.width≤W∧q.2≤K := by
  let box:=sealForm (scr.2 i).2
  have H:=chartPrices_work box len amp longer W K h hw
  have F : box.2.1≤f:=Nat.le_of_lt_succ (scr.2 i).2.val.2.1.isLt
  have E:=storedForm_spec scr w i
  have S:=(H.2.1).trans (Nat.mul_le_mul_right K F)
  unfold storedPrices
  dsimp only
  rw [E.1]
  dsimp only
  refine ⟨?_,H.2.2⟩
  change (storedForm (panelTable scr) w i).2+((chartPrices box len amp longer).map Prod.snd).sum+2*(chartPrices box len amp longer).length+3≤_
  have R:=E.2
  rw [H.1]
  omega

theorem storedEdgePrice_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ)
    (t : Fin (storedEdgeCount (panelTable scr) w i len amp longer))
    (h : ∀ j,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost j).2≤K)
    (hw : ∀ j,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost j).1.width≤W) :
    (storedEdgePrice (panelTable scr) w i len amp longer t).1.width≤W ∧
    (storedEdgePrice (panelTable scr) w i len amp longer t).2≤K+(3*cap+1)*(w+1)+4+f*K+4*f+6 := by
  let p:=storedPrices (panelTable scr) w i len amp longer
  have H:=storedPrices_work scr w i len amp longer W K h hw
  have P:=H.2 (p.1.get t) (List.get_mem ..)
  have L : t.val<f+1:=by
    have E : storedEdgeCount (panelTable scr) w i len amp longer≤f:=by
      rw [storedEdgeCount_read]
      exact Nat.le_of_lt_succ (scr.2 i).2.val.2.1.isLt
    exact t.isLt.trans_le (E.trans (Nat.le_succ f))
  refine ⟨P.1,?_⟩
  change (p.1.get t).2+p.2+2*t.val+3≤_
  have A : p.2≤(3*cap+1)*(w+1)+4+f*K+2*f+3:=H.1
  have F:=P.2
  omega

#print axioms chartPrices_work
#print axioms storedPrices_work
#print axioms storedEdgePrice_work
end KiwiLean.R412.BitWork
