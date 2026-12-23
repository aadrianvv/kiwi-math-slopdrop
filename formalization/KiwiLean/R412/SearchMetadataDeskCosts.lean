import KiwiLean.R412.SearchMetadataDeskPayload
import KiwiLean.R412.SearchTerminalScriptPricesCost
import KiwiLean.R412.SearchTerminalScriptBill
/-! True fees of an arbitrary physical chart association list, without charging the semantic universe enumeration. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M N m k slots h v f j cap : ℕ} {B : Type}
theorem deskPrices_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ)
    (h : ∀ t,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost t).2≤K)
    (hw : ∀ t,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost t).1.width≤W) :
    (storedPrices desk w i len amp longer).2≤(3*cap+1)*(w+1)+4+f*K+2*f+3 ∧
    ∀ q∈(storedPrices desk w i len amp longer).1,q.1.width≤W∧q.2≤K := by
  let box:=sealForm (scr.2 i).2
  have H:=chartPrices_work box len amp longer W K h hw
  have F : box.2.1≤f:=Nat.le_of_lt_succ (scr.2 i).2.val.2.1.isLt
  have E:=ok.read i
  have S:=(H.2.1).trans (Nat.mul_le_mul_right K F)
  unfold storedPrices
  dsimp only
  rw [E.1]
  dsimp only
  refine ⟨?_,H.2.2⟩
  change (storedForm desk w i).2+((chartPrices box len amp longer).map Prod.snd).sum+2*(chartPrices box len amp longer).length+3≤_
  have R:=E.2
  rw [H.1]
  omega

theorem deskEdgePrice_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ)
    (t : Fin (storedEdgeCount desk w i len amp longer))
    (h : ∀ j,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost j).2≤K)
    (hw : ∀ j,((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost j).1.width≤W) :
    (storedEdgePrice desk w i len amp longer t).1.width≤W ∧
    (storedEdgePrice desk w i len amp longer t).2≤K+(3*cap+1)*(w+1)+4+f*K+4*f+6 := by
  let p:=storedPrices desk w i len amp longer
  have H:=deskPrices_work scr w desk ok i len amp longer W K h hw
  have P:=H.2 (p.1.get t) (List.get_mem ..)
  have L : t.val<f+1:=by
    have E : storedEdgeCount desk w i len amp longer≤f:=by
      rw [deskEdgeCount_read scr w desk ok]
      exact Nat.le_of_lt_succ (scr.2 i).2.val.2.1.isLt
    exact t.isLt.trans_le (E.trans (Nat.le_succ f))
  refine ⟨P.1,?_⟩
  change (p.1.get t).2+p.2+2*t.val+3≤_
  have A : p.2≤(3*cap+1)*(w+1)+4+f*K+2*f+3:=H.1
  have F:=P.2
  omega


variable [DecidableEq B]
theorem deskShare_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n) (T : ℕ)
    (H : (chartShare (sealForm (scr.2 i).2).2.2.2 len score amp longer d C width paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) aux index draw grid x y).2≤T) :
    (scriptShare desk w tag i len score amp longer d C width paint forbid aux index draw grid x y).2≤
      T+(3*cap+1)*(w+1)+7 := by
  unfold scriptShare
  dsimp only
  rw [(ok.read i).1]
  dsimp only
  have B:=(ok.read i).2
  omega

#print axioms deskPrices_work
#print axioms deskEdgePrice_work
#print axioms deskShare_work
end KiwiLean.R412.BitWork
