import KiwiLean.R412.SearchTerminalScriptPermit
import KiwiLean.R412.SearchTerminalScriptShare
/-! The actual chart-test list need not coincide with a classical univ.toList order. Every physical cell reads the original payload, with its real scan charge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M N m k slots h v f j cap : ℕ} {B : Type}
structure DeskAgrees (scr:PanelForms.Script B (Fin e) v f j cap) (w:ℕ)
    (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))):Prop where
  cell:∀i,(storedForm desk w i).1=some ((scr.2 i).1,sealForm (scr.2 i).2)
  size:desk.length≤cap
theorem DeskAgrees.read {scr:PanelForms.Script B (Fin e) v f j cap} {w:ℕ}
    {desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))} (H:DeskAgrees scr w desk) (i:Fin scr.1.val):
    (storedForm desk w i).1=some ((scr.2 i).1,sealForm (scr.2 i).2) ∧ (storedForm desk w i).2≤(3*cap+1)*(w+1)+4 := by
  refine ⟨H.cell i,?_⟩
  have P:=Routing.Diagram.Search.ForestMeter.pegRead_work none i desk
  have C:(3*desk.length+1)≤3*cap+1:=Nat.add_le_add_right (Nat.mul_le_mul_left 3 H.size) 1
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.trans C)) 4
theorem deskPrices_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) :
    (storedPrices desk w i len amp longer).1=
      chartPrices (sealForm (scr.2 i).2) len amp longer := by
  unfold storedPrices
  dsimp only
  rw [(ok.read i).1]

theorem deskEdgeCount_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) :
    storedEdgeCount desk w i len amp longer=(scr.2 i).2.val.2.1.val := by
  rw [storedEdgeCount,deskPrices_read scr w desk ok]
  simp [chartPrices,sealForm]

private theorem deskSameGet {X : Type} {p q : List X} (h : p=q) (k : Fin p.length) :
    p.get k=q.get (Fin.cast (congrArg List.length h) k) := by
  subst q
  rfl

theorem deskEdgePrice_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (k : Fin (storedEdgeCount desk w i len amp longer)) :
    (storedEdgePrice desk w i len amp longer k).1=
      ((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost (Fin.cast (deskEdgeCount_read scr w desk ok i len amp longer) k)).1 := by
  let p:=(storedPrices desk w i len amp longer).1
  let q:=chartPrices (sealForm (scr.2 i).2) len amp longer
  have E:p=q:=deskPrices_read scr w desk ok i len amp longer
  have H : p.get k=q.get (Fin.cast (congrArg List.length E) k):=deskSameGet E k
  change (p.get k).1=_
  rw [H]
  simp [q,chartPrices,sealForm]
  rfl


variable [DecidableEq B]
theorem deskShare_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (T : Finset (Fin n))
    (σ : Slots (Fin n) (Fin e) l M→Fin k) (x y : Fin n)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e)
    (hT : ∀ x,(aux x).1=true↔x∈T)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.selector scr (fun x=>(tag x).1) i
    (scriptShare desk w tag i len score amp longer d C width paint forbid aux index draw grid x y).1=
      A.sharingSafe S T C.read (fun x y=>(d x y).1.read) P width.1.read σ x y := by
  dsimp only
  unfold scriptShare
  dsimp only
  rw [(ok.read i).1]
  dsimp only
  rw [chartShare_read (sealForm (scr.2 i).2).2.2.2 len score amp longer d C width paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) aux index draw grid P Y T σ x y hL hd hP hY hT hg hdraw]
  rw [←physicalName_spec scr tag w i]
  rfl

theorem deskEdgePrice_spec (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (tag : Fin n→B×ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ)
    (Y : Fin e→Finset (Fin n)) (amp longer : Fraction×ℕ) (hL : CertifiedTape longer.1)
    (t : Fin (storedEdgeCount desk w i len amp longer)) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.selector scr (fun x=>(tag x).1) i
    CertifiedTape (storedEdgePrice desk w i len amp longer t).1 ∧
      (storedEdgePrice desk w i len amp longer t).1.read=
        (A.cuts S).cost (Fin.cast (deskEdgeCount_read scr w desk ok i len amp longer) t) := by
  dsimp only
  rw [deskEdgePrice_read scr w desk ok]
  let s:=(sealForm (scr.2 i).2).2.2.2
  let q:=Fin.cast (deskEdgeCount_read scr w desk ok i len amp longer) t
  refine ⟨cellCuts_cert s len amp longer hL q,?_⟩
  have H:=cellCuts_read s len score amp longer Y (fun x=>(tagTest tag (scr.2 i).1 x w).1) hL
  have E:=congrArg (fun C : Cuts (Fin (scr.2 i).2.val.1.val) (Fin (scr.2 i).2.val.2.1.val)=>C.cost q) H
  let original:=(scr.2 i).2.val.2.2.2
  let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
  let F:=fun g : PanelForms.Form (Fin e) (scr.2 i).2.val.1.val (scr.2 i).2.val.2.1.val (scr.2 i).2.val.2.2.1.val=>
    ((PanelForms.interpret g (fun x=>decide ((tag x).1=(scr.2 i).1))).cuts S).cost q
  have E2:=congrArg F (freezeForm_spec original)
  exact E.trans E2

#print axioms DeskAgrees.read
#print axioms deskEdgeCount_read
#print axioms deskEdgePrice_spec
#print axioms deskShare_read
end KiwiLean.R412.BitWork
