import KiwiLean.R412.SearchTerminalChartCandidate
import KiwiLean.R412.SearchTerminalScriptShare

/-! Address each actual blueprint candidate by its original stored
chart ordinal, retain the first source-order candidate, and use the
same real physical grid on every chart. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M m k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

def scriptCandidate (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n) : Option Fraction×ℕ :=
  let p:=storedForm desk w i
  match p.1 with
  | none=>(none,p.2+2)
  | some (colour,box)=>
    let q:=chartCandidate box.2.2.2 len score amp longer d paint forbid
      (fun x=>tagTest tag colour x w) port index draw grid x
    (q.1,q.2+p.2+3)

private theorem candidate_name (A : Accepted (Fin n) (Fin e) M m l k)
    (port : Fin e→Fin n→Bool) (x : Fin n) (N P : Name (Fin n) (Fin e)) (h : N=P) :
    A.candidate port (fun _ : Unit=>N) x ()=A.candidate port (fun _ : Unit=>P) x () := h ▸ rfl

theorem scriptCandidate_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k) (x : Fin n)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read) :
    (scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).1.map Fraction.read=
      A.candidate (fun e x=>(port e x).1) (PanelForms.selector scr (fun x=>(tag x).1)) x i := by
  unfold scriptCandidate
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  rw [chartCandidate_read (sealForm (scr.2 i).2).2.2.2 len score amp longer d paint forbid
    (fun x=>tagTest tag (scr.2 i).1 x w) port index draw grid A x hL hd hP hY hg hdraw hS hD]
  have H:=physicalName_spec scr tag w i
  change A.candidate (fun e x=>(port e x).1) (fun _ : Unit=>physicalName scr tag w i) x () = _
  rw [candidate_name A (fun e x=>(port e x).1) x _ _ H]
  rfl

#print axioms scriptCandidate_read
end KiwiLean.R412.BitWork
