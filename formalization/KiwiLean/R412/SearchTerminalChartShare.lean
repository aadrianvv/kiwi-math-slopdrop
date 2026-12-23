import KiwiLean.R412.SearchTerminalChartScores

/-! Complete finite sharing evaluator on a decoded physical FormCells.
It uses only actual signal and paint reads, global grid words,
forbidden/auxiliary membership, and the original vertex-order scan. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M k slots v f j : ℕ}

def chartShield (s : FormCells (Fin e) v f j) (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction)
    (tag : Fin n→Bool×ℕ) (forbid : Fin e→Fin n→Bool×ℕ) (aux : Fin n→Bool×ℕ) (x : Fin n) : Bool×ℕ :=
  let b:=cellBase s s.g
  let q:=terminalShield d C tag (forbid b.1) aux x
  (q.1,q.2+b.2+3)

def chartShare (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n) : Bool×ℕ :=
  terminalSharing (cellCuts s len amp longer)
    (chartScore s len score amp longer d paint forbid index draw grid)
    (chartShield s d C tag forbid aux) width x y

theorem chartShare_read (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (tag aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (T : Finset (Fin n))
    (σ : Slots (Fin n) (Fin e) l M→Fin k) (x y : Fin n)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e)
    (hT : ∀ x,(aux x).1=true↔x∈T)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.interpret (thawForm s) (fun x=>(tag x).1)
    (chartShare s len score amp longer d C width paint forbid tag aux index draw grid x y).1=
      A.sharingSafe S T C.read (fun x y=>(d x y).1.read) P width.1.read σ x y := by
  dsimp only
  let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
  let A:=PanelForms.interpret (thawForm s) (fun x=>(tag x).1)
  have Z (x : Fin n) (i : Fin f):=chartScore_read s len score amp longer d paint forbid index draw grid P Y
    (fun x=>(tag x).1) σ x i hL hd hP hY hg hdraw
  have H (x : Fin n) : (chartShield s d C tag forbid aux x).1=A.shield S T C.read (fun x y=>(d x y).1.read) x := by
    exact physicalShield_read d C tag (forbid (cellBase s s.g).1) aux x hd s S T (hY _) hT
  exact physicalSharing_read s len score amp longer Y (fun x=>(tag x).1) _ _ width T C.read _
    P σ x y hL (fun x i=>(Z x i).1) H (fun x i=>(Z x i).2)

#print axioms chartShare_read
end KiwiLean.R412.BitWork
