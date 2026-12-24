import KiwiLean.R412.SearchTerminalScriptCandidate
import KiwiLean.R412.SearchTerminalLocateCert

/-! Compact candidate outputs are certified by the literal physical
chart point evaluator, even before the first matching name is known. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

theorem chartCandidate_cert (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag : Fin n→Bool×ℕ) (port : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots≃Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (x : Fin n) (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (q : Fraction) (h : (chartCandidate s len score amp longer d paint forbid tag port index draw grid x).1=some q) :
    CertifiedTape q := by
  let Q:=cellCuts s len amp longer
  let z:=chartScore s len score amp longer d paint forbid index draw grid x
  let b:=cellBase s s.g
  let shift:=terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer
  let nominal:=timesPaid amp (score b.1 x)
  exact terminalCandidate_cert Q z (tag x) (fun e=>port e x) b.1 (cellReverse s s.g) shift nominal
    (cellCuts_cert s len amp longer hL)
    (fun i=>(chartScore_read s len score amp longer d paint forbid index draw grid P Y
      (fun x=>(tag x).1) σ x i hL hd hP hY hg hdraw).1) q h

theorem scriptCandidate_cert (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (x : Fin n) (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (q : Fraction) (h : (scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).1=some q) :
    CertifiedTape q := by
  unfold scriptCandidate at h
  dsimp only at h
  rw [(storedForm_spec scr w i).1] at h
  exact chartCandidate_cert (sealForm (scr.2 i).2).2.2.2 len score amp longer d paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) port index draw grid P Y σ x hL hd hP hY hg hdraw q h

#print axioms chartCandidate_cert
#print axioms scriptCandidate_cert
end KiwiLean.R412.BitWork
