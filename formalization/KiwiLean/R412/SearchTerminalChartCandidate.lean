import KiwiLean.R412.SearchTerminalChartScores
import KiwiLean.R412.SearchTerminalCandidateBridge

/-! The actual physical chart candidate, including the nominal
junction score, selected local shift and all tie-breaking decisions.
The same shared grid scores are read as in the crowding guard. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M m k slots v f j : ℕ}

def chartCandidate (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag : Fin n→Bool×ℕ) (port : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots→Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (x : Fin n) : Option Fraction×ℕ :=
  let Q:=cellCuts s len amp longer
  let z:=chartScore s len score amp longer d paint forbid index draw grid x
  let b:=cellBase s s.g
  let shift:=terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer
  let nominal:=timesPaid amp (score b.1 x)
  let c:=terminalCandidate Q z (tag x) (fun e=>port e x) b.1 (cellReverse s s.g) shift nominal
  (c.1,c.2+b.2+3)

theorem chartCandidate_read (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag : Fin n→Bool×ℕ) (port : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots≃Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (A : Accepted (Fin n) (Fin e) M m l k) (x : Fin n)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read) :
    (chartCandidate s len score amp longer d paint forbid tag port index draw grid x).1.map Fraction.read=
      A.candidate (fun e x=>(port e x).1) (fun _ : Unit=>PanelForms.interpret (thawForm s) (fun x=>(tag x).1)) x () := by
  let name:=PanelForms.interpret (thawForm s) (fun x=>(tag x).1)
  let Q:=cellCuts s len amp longer
  let z:=chartScore s len score amp longer d paint forbid index draw grid x
  let b:=cellBase s s.g
  let shift:=terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer
  let nominal:=timesPaid amp (score b.1 x)
  have hc:=cellCuts_cert s len amp longer hL
  have H (i : Fin f):=chartScore_read s len score amp longer d paint forbid index draw grid A.colors
    A.report.S.forbidden (fun x=>(tag x).1) A.grid x i hL hd hP hY hg hdraw
  have HS:=terminalShift_spec (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer hL
  have HQ : Q.mathCuts=name.cuts A.report.S:=by rw [hS];exact cellCuts_read s len score amp longer A.report.S.forbidden (fun x=>(tag x).1) hL
  have HR (i : Fin f) : (z i).1.read=(name.channels A.report.S).scores A.report.d A.colors x A.grid i:=by
    rw [hS,hD];exact (H i).2
  have Hshift : shift.1.read=name.shift A.report.S name.g:=by
    rw [hS];exact HS.2
  have Hnom : nominal.1.read=A.report.S.amp*A.report.S.score b.1 x:=by rw [hS];exact timesPaid_read ..
  exact terminalCandidate_exact A (fun e x=>(port e x).1) s (fun x=>(tag x).1) x Q z
    (tag x) (fun e=>port e x) b.1 (cellReverse s s.g) shift nominal hc (fun i=>(H i).1) HS.1
    (timesPaid_cert ..) HQ rfl rfl rfl rfl rfl rfl HR rfl (fun _=>rfl) rfl rfl Hshift Hnom

#print axioms chartCandidate_read
end KiwiLean.R412.BitWork
