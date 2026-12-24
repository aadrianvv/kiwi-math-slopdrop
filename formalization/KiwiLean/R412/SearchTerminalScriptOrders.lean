import KiwiLean.R412.SearchTerminalScriptLane
import KiwiLean.R412.SearchTerminalLimits
import KiwiLean.R412.PrintedProgram

/-! The exact original Blueprint.orders path, with the original vertex
order and physical frozen name chart. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M m k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

def terminalOrderScale (b amp Δ : Fraction×ℕ) (M : ℕ) :=
  qTimes (qTimes (qTimes (qConst 10) (qPow b 2)) amp) (terminalAmpScale Δ (qNat M))

theorem terminalOrderScale_read (b amp Δ : Fraction×ℕ) (M : ℕ) :
    (terminalOrderScale b amp Δ M).1.read=10*b.1.read^2*amp.1.read*(ampScale Δ.1.read M) := by
  simp [terminalOrderScale,terminalAmpScale_read]

def scriptOrder (rows : List (Fin n)) (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (scale : Fraction×ℕ) (r : List (Fin a)) (i : Fin e) (left right : Fin n) (closed : Bool)
    (dist : Fin n→Fin n→ℕ×ℕ) : List (Fin n)×ℕ :=
  let display:=fun x=>scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i
  let out:=terminalLane rows (fun x=>((display x).1.1,(display x).2+2))
    (fun x=>((display x).1.2,(display x).2+2)) scale left right closed dist
  (out.1,out.2+scale.2)

theorem scriptOrder_exact (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    (rows : List (Fin n)) (r : List (Fin scr.1.val)) (i : Fin e) (left right : Fin n) (closed : Bool)
    (dist : Fin n→Fin n→ℕ×ℕ) (scale : Fraction×ℕ)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read) :
    (scriptOrder rows (panelTable scr) w tag len score amp longer d paint forbid port index draw grid scale r i left right closed dist).1=
      (Lane.ofDisplay (A.display (fun j x=>(port j x).1) (PanelForms.selector scr (fun x=>(tag x).1)) r)
        rows scale.1.read i left right closed).greedy (fun x y=>(dist x y).1) := by
  let display:=fun x=>scriptDisplayRow (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i
  have H (x : Fin n):=scriptDisplayRow_exact scr w tag len score amp longer d paint forbid port index draw grid A r x i hL hd hP hY hg hdraw hS hD
  exact terminalLane_ofDisplay rows (fun x=>((display x).1.1,(display x).2+2))
    (fun x=>((display x).1.2,(display x).2+2)) scale left right closed dist _ i
    (fun x=>congrArg Prod.fst (H x).2) (fun x=>congrArg Prod.snd (H x).2)

theorem scriptOrder_blueprint (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    {I L F Y : Type} {N a' : ℕ} {q : Fin e→ℕ}
    (J : Blueprint (Fin n) (Fin e) (Fin scr.1.val) F Y) (Z : Menu (Fin n) I (Fin e) (Fin a'))
    (T : Tables (Fin n) I L (Fin e) N m q)
    (dist : Fin n→Fin n→ℕ×ℕ) (b Δ : Fraction×ℕ) (i : Fin e)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read)
    (hn : J.name=PanelForms.selector scr (fun x=>(tag x).1))
    (hport : J.port=fun i x=>(port i x).1) (hDist : J.d=fun x y=>(dist x y).1)
    (hb : b.1.read=T.b) (hΔ : Δ.1.read=Z.Δ) :
    (scriptOrder T.vertices (panelTable scr) w tag len score amp longer d paint forbid port index draw grid
      (terminalOrderScale b amp Δ M) J.picks i (J.left i) (J.right i) (J.closed i) dist).1=J.orders Z T A i := by
  rw [scriptOrder_exact scr w tag len score amp longer d paint forbid port index draw grid A T.vertices J.picks i
    (J.left i) (J.right i) (J.closed i) dist (terminalOrderScale b amp Δ M) hL hd hP hY hg hdraw hS hD]
  unfold Blueprint.orders
  rw [hn,hport,hDist,terminalOrderScale_read,hb,hΔ]
  have H : A.report.S.amp=amp.1.read:=congrArg Signals.amp hS
  rw [H]

#print axioms scriptOrder_blueprint

#print axioms terminalOrderScale_read
#print axioms scriptOrder_exact
end KiwiLean.R412.BitWork
