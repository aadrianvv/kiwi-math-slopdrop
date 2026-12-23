import KiwiLean.R412.SearchTerminalChart
import KiwiLean.R412.SearchMetadataScriptTable

/-! Materialized exact edge-price rows for every original stored
name, including repeated legal forms. Only its finite local edge
list is emitted; the dependent permit indices address that list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter
variable {e a v f j cap : ℕ} {B : Type}

def chartPrices (box : FormBox (Fin e)) (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) :
    List (Fraction×ℕ) :=
  (List.finRange box.2.1).map (fun i=>(cellCuts box.2.2.2 len amp longer).cost i)

def storedPrices (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) : List (Fraction×ℕ)×ℕ :=
  let p:=storedForm desk w i
  match p.1 with
  | none=>([],p.2+2)
  | some (_,box)=>
    let q:=chartPrices box len amp longer
    (q,p.2+(q.map Prod.snd).sum+2*q.length+3)

def storedEdgeCount (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) : ℕ :=
  (storedPrices desk w i len amp longer).1.length

def storedEdgePrice (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (k : Fin (storedEdgeCount desk w i len amp longer)) : Fraction×ℕ :=
  let p:=storedPrices desk w i len amp longer
  let q:=p.1.get k
  (q.1,q.2+p.2+2*k.val+3)

theorem storedPrices_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) :
    (storedPrices (panelTable scr) w i len amp longer).1=
      chartPrices (sealForm (scr.2 i).2) len amp longer := by
  unfold storedPrices
  dsimp only
  rw [(storedForm_spec scr w i).1]

theorem storedEdgeCount_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) :
    storedEdgeCount (panelTable scr) w i len amp longer=(scr.2 i).2.val.2.1.val := by
  rw [storedEdgeCount,storedPrices_read]
  simp [chartPrices,sealForm]

private theorem sameGet {X : Type} {p q : List X} (h : p=q) (k : Fin p.length) :
    p.get k=q.get (Fin.cast (congrArg List.length h) k) := by
  subst q
  rfl

theorem storedEdgePrice_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (k : Fin (storedEdgeCount (panelTable scr) w i len amp longer)) :
    (storedEdgePrice (panelTable scr) w i len amp longer k).1=
      ((cellCuts (sealForm (scr.2 i).2).2.2.2 len amp longer).cost (Fin.cast (storedEdgeCount_read scr w i len amp longer) k)).1 := by
  let p:=(storedPrices (panelTable scr) w i len amp longer).1
  let q:=chartPrices (sealForm (scr.2 i).2) len amp longer
  have E:p=q:=storedPrices_read scr w i len amp longer
  have H : p.get k=q.get (Fin.cast (congrArg List.length E) k):=sameGet E k
  change (p.get k).1=_
  rw [H]
  simp [q,chartPrices,sealForm]
  rfl

#print axioms storedEdgePrice_read
end KiwiLean.R412.BitWork
