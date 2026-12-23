import KiwiLean.R412.SearchTerminalScriptRun
import KiwiLean.R412.SearchTerminalScriptGuardCost
import KiwiLean.R412.SearchTerminalScriptOutputCost
import KiwiLean.R412.SearchTerminalFinishUniform

/-! The terminal composition includes the true rejection/retry and
success branches. This combines the explicit finite gate, lane and
frame bounds rather than giving the final program a unit-cost oracle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {n e l M slots a a' h z t p y gsize : ℕ} {B : Type} [DecidableEq B]

theorem scriptRun_work (i : (Fin n⊕Fin z)≃Fin t)
    (desk : List (Fin a×Option (B×FormBox (Fin e)))) (blue : List (Fin a'×Option (B×FormBox (Fin e))))
    (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin a→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (N extra : ℕ) (extras : Bool×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (rows : List (Fin n)) (picks : List (Fin a'))
    (left right : Fin e→Fin n) (closed : Fin e→Bool) (edges : List (Fin e)) (piece : Fin e→Fin p)
    (src dst : Fin p→Fin n⊕Fin z) (dist : Fin n→Fin n→ℕ×ℕ) (size : ℕ)
    (D : Diagram (Fin y) (Fin p)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin gsize)) (mt : Fin gsize→Fin n⊕Fin z)
    (P Work Dist Fee C₁ C₂ : ℕ)
    (guard₁ : (scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid).1.2≤C₁)
    (guard₂ : (scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid).2.2≤C₂)
    (horder : ∀ e,(scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid
      (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist).1.length≤P)
    (corder : ∀ e,(scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid
      (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist).2≤Work)
    (hDist : ∀ x y,(dist x y).1≤Dist) (hFee : ∀ x y,(dist x y).2≤Fee) :
    (scriptRun i desk blue w tag len score amp longer d width point active label mass
      b Δ K N extra extras paint forbid aux index draw grid port rows picks left right closed
      edges piece src dst dist size D u g mt).2≤
      extras.2+C₁+C₂+
      examineBill t p y gsize n (max size Dist) (P+2) (ordinalPathBill n z t p P Work edges.length)
        (ordinalFeeBill n z t p Fee edges.length) (2*(p*(P+2)))+3+4 := by
  let check:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
  let order:=fun e=>scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid
      (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist
  let finish:=terminalFinish i edges piece src dst closed order dist size n D u g mt
  have H:=terminalFinish_uniform i edges piece src dst closed order dist size n D u g mt P Work Dist Fee horder corder hDist hFee
  have G:=terminalTry_work extras check.1 check.2 finish
  change (terminalTry extras check.1 check.2 finish).2≤_
  change check.1.2≤C₁ at guard₁
  change check.2.2≤C₂ at guard₂
  change finish.2≤_ at H
  omega

#print axioms scriptRun_work
end KiwiLean.R412.BitWork
