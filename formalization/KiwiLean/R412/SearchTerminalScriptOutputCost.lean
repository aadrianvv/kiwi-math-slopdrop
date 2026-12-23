import KiwiLean.R412.SearchTerminalScriptOrders
import KiwiLean.R412.SearchTerminalDisplayCost
import KiwiLean.R412.SearchTerminalLaneBill

/-! Composition bounds for the stored script, physical candidate scan,
literal display, and actual occupied-lane order. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
variable {n e l M slots a : ℕ} {B : Type} [DecidableEq B]

theorem scriptDisplayRow_work (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (r : List (Fin a)) (x : Fin n) (i : Fin e)
    (W K C F : ℕ) (hW : 3≤W) (hK : 1≤K)
    (hp : ∀ j,(port j x).2≤K)
    (hc : ∀ j,(scriptCandidate desk w tag j len score amp longer d paint forbid port index draw grid x).2≤C)
    (hw : ∀ j q,(scriptCandidate desk w tag j len score amp longer d paint forbid port index draw grid x).1=some q→q.width≤W)
    (hf : ∀ j,(scriptDisplayData desk w j len amp longer).2≤F)
    (hr : ∀ j,((scriptDisplayData desk w j len amp longer).1.getD (i,(false,1),(zeroTape,1))).2.1.2≤K)
    (hs : ∀ j,let s:=((scriptDisplayData desk w j len amp longer).1.getD (i,(false,1),(zeroTape,1))).2.2
      s.1.width≤W∧s.2≤K)
    (hn : ∀ j,(timesPaid amp (score j x)).1.width≤W∧(timesPaid amp (score j x)).2≤K) :
    let p:=scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i
    p.1.2.width≤stageW W 2 ∧ p.2≤displayBill e W K (1+r.length*(C+2))+a*(F+2)+3 := by
  let cand:=fun j=>scriptCandidate desk w tag j len score amp longer d paint forbid port index draw grid x
  let loc:=terminalLocate cand r
  let fields:=fun j=>(scriptDisplayData desk w j len amp longer).1.getD (i,(false,1),(zeroTape,1))
  have H:=terminalDisplayRow_work (fun j=>port j x) loc (fun j=>(fields j).1) (fun j=>(fields j).2.1)
    (fun j=>(fields j).2.2) (fun j=>timesPaid amp (score j x)) i W K (1+r.length*(C+2)) hW hK hp hr hs hn
    (fun j q=>terminalLocate_width cand W hw r j q) (terminalLocate_work cand C hc r)
  have sumBound (xs : List (Fin a)) :
      ((xs.map (fun j=>(scriptDisplayData desk w j len amp longer).2+2)).sum)≤xs.length*(F+2) := by
    induction xs with
    | nil=>simp
    | cons j xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have h:=hf j
      omega
  have E:=sumBound (List.finRange a)
  rw [List.length_finRange] at E
  refine ⟨H.1,?_⟩
  change (terminalDisplayRow (fun j=>port j x) loc (fun j=>(fields j).1) (fun j=>(fields j).2.1)
    (fun j=>(fields j).2.2) (fun j=>timesPaid amp (score j x)) i).2+
      ((List.finRange a).map (fun j=>(scriptDisplayData desk w j len amp longer).2+2)).sum+3≤_
  have h:=H.2
  omega

theorem scriptOrder_work (rows : List (Fin n)) (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (scale : Fraction×ℕ)
    (r : List (Fin a)) (i : Fin e) (left right : Fin n) (closed : Bool) (dist : Fin n→Fin n→ℕ×ℕ)
    (W K D : ℕ) (hW : 6≤W) (hscale : scale.1.width≤W) (cscale : scale.2≤K)
    (hp : ∀ x,(scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i).1.2.width≤W)
    (cp : ∀ x,(scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i).2+2≤K)
    (cd : ∀ x y,(dist x y).2≤D) :
    let display:=fun x=>scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i
    let Q:=(filterRows (fun x=>((display x).1.1,(display x).2+2)) rows).1.length
    let out:=scriptOrder rows desk w tag len score amp longer d paint forbid port index draw grid scale r i left right closed dist
    Q≤rows.length∧out.1.length≤Q*Q∧out.2≤laneBill n rows.length Q W K D+K := by
  let display:=fun x=>scriptDisplayRow desk w tag len score amp longer d paint forbid port index draw grid r x i
  have H:=terminalLane_work rows (fun x=>((display x).1.1,(display x).2+2)) (fun x=>((display x).1.2,(display x).2+2))
    scale left right closed dist W K D hW hp hscale cp cscale cp cd
  exact ⟨H.1,H.2.1,Nat.add_le_add H.2.2 cscale⟩

#print axioms scriptDisplayRow_work
#print axioms scriptOrder_work
end KiwiLean.R412.BitWork
