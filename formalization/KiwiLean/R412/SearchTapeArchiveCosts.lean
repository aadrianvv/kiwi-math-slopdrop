import KiwiLean.R412.SearchTapeScriptArchive
import KiwiLean.R412.SearchTapePublishedPrice
import KiwiLean.R412.SearchTerminalScriptRunCost

/-! The guard, winning order, topology/metric verifier and physical
path/fee output cost are all additive. No fee/cap is guessed on a
winning price, because the ratio words have their direct size theorem. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions PrivateGrid
variable {n e l M N m k slots a a' h v f j cap v' f' j' cap' z t p y gsize:ℕ} {B:Type} [DecidableEq B]
theorem archiveScript_sized (i : (Fin n⊕Fin z)≃Fin t)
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
    (hs ht : Fin p→Fin y×ℕ) (u : Fin y→(Fin n⊕Fin z)×ℕ) (g : Adj (Fin gsize)) (mt : Fin gsize→(Fin n⊕Fin z)×ℕ):
    Sized (3*(max gsize (t*n)+3)+1) (archiveScript i desk blue w tag len score amp longer d width point active label mass b Δ K N extra extras paint forbid aux index draw grid port rows picks left right closed edges piece src dst dist size hs ht u g mt).1:=by
  apply publishGate_sized

theorem archiveScript_cost (i : (Fin n⊕Fin z)≃Fin t)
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
    (hs ht : Fin p→Fin y×ℕ) (u : Fin y→(Fin n⊕Fin z)×ℕ) (g : Adj (Fin gsize)) (mt : Fin gsize→(Fin n⊕Fin z)×ℕ)
    (P Work Dist Fee Raw GuardA GuardB:ℕ)
    (ga:(scriptGuard desk w tag len score amp longer d width point active label mass b Δ K N extra paint forbid aux index draw grid).1.2≤GuardA)
    (gb:(scriptGuard desk w tag len score amp longer d width point active label mass b Δ K N extra paint forbid aux index draw grid).2.2≤GuardB)
    (hp:∀e,(scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist).1.length≤P)
    (hk:∀e,(scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist).2≤Work)
    (bd:∀i j,(dist i j).1≤Dist) (fd:∀i j,(dist i j).2≤Fee)
    (ss:∀j,(hs j).2≤Raw) (ds:∀j,(ht j).2≤Raw) (uu:∀j,(u j).2≤Raw) (em:∀j,(mt j).2≤Raw):
    let q:=edges.length
    let V:=examineBill t p y gsize n (max size Dist) (P+2) (ordinalPathBill n z t p P Work q)
      (ordinalFeeBill n z t p Fee q) (2*(p*(P+2)))+3
    (archiveScript i desk blue w tag len score amp longer d width point active label mass b Δ K N extra extras paint forbid aux index draw grid port rows picks left right closed edges piece src dst dist size hs ht u g mt).2≤extras.2+GuardA+GuardB+V+4+bakeBill n z p y gsize q P Work size Dist Fee Raw+4:=by
  intro q vfy
  let c:=scriptGuard desk w tag len score amp longer d width point active label mass b Δ K N extra paint forbid aux index draw grid
  let pick:=fun e=>scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid (terminalOrderScale b amp Δ M) picks e (left e) (right e) (closed e) dist
  have H:=publishGate_cost i edges piece src dst closed pick dist size n hs ht u g mt extras c.1 c.2 P Work Dist Fee Raw hp hk bd fd ss ds uu em
  have ez:extras.2+c.1.2+c.2.2≤extras.2+GuardA+GuardB:=Nat.add_le_add (Nat.add_le_add_left ga _) gb
  exact H.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ez vfy) 4) _) 4)
#print axioms archiveScript_sized
#print axioms archiveScript_cost
end KiwiLean.R412.BitWork
