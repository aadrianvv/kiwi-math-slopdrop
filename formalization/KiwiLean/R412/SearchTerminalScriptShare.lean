import KiwiLean.R412.SearchTerminalChartShare
import KiwiLean.R412.SearchMetadataScriptTable

/-! Address the actual frozen chart script by its original ordinal.
The dependent V/F/K cardinalities belong to the stored chart, and
repeated forms retain their original separate names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

def scriptShare (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n) : Bool×ℕ :=
  let p:=storedForm desk w i
  match p.1 with
  | none=>(false,p.2+2)
  | some (colour,box)=>
    let q:=chartShare box.2.2.2 len score amp longer d C width paint forbid
      (fun x=>tagTest tag colour x w) aux index draw grid x y
    (q.1,q.2+p.2+3)

theorem scriptShare_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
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
    (scriptShare (panelTable scr) w tag i len score amp longer d C width paint forbid aux index draw grid x y).1=
      A.sharingSafe S T C.read (fun x y=>(d x y).1.read) P width.1.read σ x y := by
  dsimp only
  unfold scriptShare
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  rw [chartShare_read (sealForm (scr.2 i).2).2.2.2 len score amp longer d C width paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) aux index draw grid P Y T σ x y hL hd hP hY hT hg hdraw]
  rw [←physicalName_spec scr tag w i]
  rfl

#print axioms scriptShare_read
end KiwiLean.R412.BitWork
