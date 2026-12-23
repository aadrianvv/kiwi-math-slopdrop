import KiwiLean.R412.SearchTerminalScriptDisplay
import KiwiLean.R412.SearchTerminalScriptCert
import KiwiLean.R412.SearchTerminalPhysicalLane

/-! Literal terminal display on the frozen program, including cost of
recovering the selected name's original fields. The scan charges every
static script row once, which is an honest overbound on selective lookup. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M m k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

def scriptDisplayRow (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (r : List (Fin a)) (x : Fin n) (i : Fin e) :
    (Bool×Fraction)×ℕ :=
  let loc:=terminalLocate (fun j=>scriptCandidate desk w tag j len score amp longer d paint forbid port index draw grid x) r
  let fields:=fun j=>(scriptDisplayData desk w j len amp longer).1.getD (i,(false,1),(zeroTape,1))
  let p:=terminalDisplayRow (fun j=>port j x) loc (fun j=>(fields j).1) (fun j=>(fields j).2.1)
    (fun j=>(fields j).2.2) (fun j=>timesPaid amp (score j x)) i
  (p.1,p.2+((List.finRange a).map (fun j=>(scriptDisplayData desk w j len amp longer).2+2)).sum+3)

theorem scriptDisplayRow_exact (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    (r : List (Fin scr.1.val)) (x : Fin n) (i : Fin e)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read) :
    let p:=scriptDisplayRow (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i
    let Z:=A.display (fun j x=>(port j x).1) (PanelForms.selector scr (fun x=>(tag x).1)) r
    CertifiedTape p.1.2 ∧ (p.1.1,p.1.2.read)=(Z.onEdge i x,Z.pos i x) := by
  dsimp only
  let cand:=fun j=>scriptCandidate (panelTable scr) w tag j len score amp longer d paint forbid port index draw grid x
  let loc:=terminalLocate cand r
  let fields:=fun j=>(scriptDisplayData (panelTable scr) w j len amp longer).1.getD (i,(false,1),(zeroTape,1))
  let name:=PanelForms.selector scr (fun x=>(tag x).1)
  have hc : ∀ j q,(cand j).1=some q→CertifiedTape q:=fun j q=>scriptCandidate_cert scr w tag j len score amp longer
    d paint forbid port index draw grid A.colors A.report.S.forbidden A.grid x hL hd hP hY hg hdraw q
  have H:=terminalLocate_exact A (fun j x=>(port j x).1) name x r cand
    (fun j=>scriptCandidate_read scr w tag j len score amp longer d paint forbid port index draw grid A x hL hd hP hY hg hdraw hS hD)
  have F (j : Fin scr.1.val) : (fields j).1=(name j).base (name j).g ∧
      (fields j).2.1.1=(name j).reverse (name j).g ∧ CertifiedTape (fields j).2.2.1 ∧
      (fields j).2.2.1.read=(name j).shift A.report.S (name j).g := by
    obtain ⟨b,rev,sh,E,B,R,C,S⟩:=scriptDisplayData_read scr w tag j len score A.report.S.forbidden amp longer hL
    simp only [fields,E,Option.getD_some]
    refine ⟨B,R,C,?_⟩
    rw [hS]
    exact S
  exact terminalDisplay_exact A (fun j x=>(port j x).1) name r x i (fun j=>port j x) loc
    (fun j=>(fields j).1) (fun j=>(fields j).2.1) (fun j=>(fields j).2.2) (fun j=>timesPaid amp (score j x))
    (fun j=>(F j).2.2.1) (fun _=>timesPaid_cert ..)
    (fun j q=>terminalLocate_cert cand r hc j q) (fun _=>rfl) H (fun j=>(F j).1)
    (fun j=>(F j).2.1) (fun j=>(F j).2.2.2) (by intro j;rw [hS];exact timesPaid_read ..)

#print axioms scriptDisplayRow_exact
end KiwiLean.R412.BitWork
