import KiwiLean.R412.SearchTerminalBumpWires
import KiwiLean.R412.SearchTerminalPhysicalSharing

/-! All scores of a real static chart from actual measured signal,
paint and shared-grid words. The same source slots are addressed
across charts. This module contains no geometric success assumption. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M k slots v f j : ℕ}

def chartScore (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n) (i : Fin f) : Fraction×ℕ :=
  let b:=cellBase s i
  let noise:=terminalNoise (d x) (fun j y=>fenceWire paint forbid b.1 (index j) y)
    (fun j=>baseWire b.1 (index j)) (fun j=>capWire (index j).2.1 M) draw grid
  let q:=terminalScore (cellInitial s len score amp longer x i) noise (cellReverse s i)
  (q.1,q.2+b.2+3)

theorem chartScore_read (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots≃Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (tag : Fin n→Bool)
    (σ : Slots (Fin n) (Fin e) l M→Fin k) (x : Fin n) (i : Fin f)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.interpret (thawForm s) tag
    CertifiedTape (chartScore s len score amp longer d paint forbid index draw grid x i).1 ∧
    (chartScore s len score amp longer d paint forbid index draw grid x i).1.read=
      (A.channels S).scores (fun x y=>(d x y).1.read) P x σ i := by
  dsimp only
  let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
  let A:=PanelForms.interpret (thawForm s) tag
  let b:=cellBase s i
  have B : b.1=A.base i:=rfl
  have H := cellInitial_read s len score amp longer Y tag x i hL
  let fence:=fun j y=>fenceWire paint forbid b.1 (index j) y
  let matchBase:=fun j=>baseWire b.1 (index j)
  let cap:=fun j=>capWire (index j).2.1 M
  have C:=terminalNoise_channel (A.channels S) d P σ i index fence matchBase cap draw grid x hd
    (fun j=>(capWire_read (index j).2.1 M).1)
    (by intro j; change decide ((index j).1=b.1)=true ↔ (index j).1=(A.channels S).base i;rw [B];exact decide_eq_true_iff)
    (by intro j y; exact fenceWire_read paint forbid b.1 (index j) y P Y hP hY)
    (fun j=>(capWire_read (index j).2.1 M).2) hdraw hg
  have T:=terminalScore_read (cellInitial s len score amp longer x i)
    (terminalNoise (d x) fence matchBase cap draw grid) (cellReverse s i) H.1
  refine ⟨T.1,?_⟩
  change (terminalScore (cellInitial s len score amp longer x i)
    (terminalNoise (d x) fence matchBase cap draw grid) (cellReverse s i)).1.read=_
  rw [T.2,H.2,C.2]
  rfl

#print axioms chartScore_read
end KiwiLean.R412.BitWork
