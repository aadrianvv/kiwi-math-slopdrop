import KiwiLean.R412.SearchTapeVerifiedFrame
import KiwiLean.R412.SearchTerminalScriptRun

/-! Drop the functional output representation after exactly the original
candidate is selected. The authoritative archive materializes host and
vertex maps, all paths and all four fee quadrants at every host edge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 130000
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {n e l M N m k slots a a' h v f j cap v' f' j' cap' z t p y gsize:ℕ} {B:Type} [DecidableEq B]

def archiveScript (i : (Fin n⊕Fin z)≃Fin t)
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
    (hs ht : Fin p→Fin y×ℕ) (u : Fin y→(Fin n⊕Fin z)×ℕ) (g : Adj (Fin gsize)) (mt : Fin gsize→(Fin n⊕Fin z)×ℕ) :
    PrivateGrid.Guarded (DiskFrame×Fraction)×ℕ :=
  let check:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
  let scale:=terminalOrderScale b amp Δ M
  let order:=fun e=>scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid scale
      picks e (left e) (right e) (closed e) dist
  publishGate i edges piece src dst closed order dist size n hs ht u g mt extras check.1 check.2

theorem archiveScript_read (i : (Fin n⊕Fin z)≃Fin t)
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
    (hs ht : Fin p→Fin y×ℕ) (u : Fin y→(Fin n⊕Fin z)×ℕ) (g : Adj (Fin gsize)) (mt : Fin gsize→(Fin n⊕Fin z)×ℕ)  (hn:0<n):
    (archiveScript i desk blue w tag len score amp longer d width point active label mass b Δ K N extra extras paint forbid aux index draw grid port rows picks left right closed edges piece src dst dist size hs ht u g mt).1.map (Option.map (fun q=>(q.1.interpret gsize,q.2.read)))=
    (scriptRun i desk blue w tag len score amp longer d width point active label mass b Δ K N extra extras paint forbid aux index draw grid port rows picks left right closed edges piece src dst dist size ⟨fun i=>(hs i).1,fun i=>(ht i).1⟩
      (fun a=>(u a).1) g (fun a=>(mt a).1)).1.map (Option.map (fun q=>
      ((⟨_,_,fun x=>(mt x).1,q.1⟩:Proposal (Fin gsize)),q.2.read))) := by
  apply publishGate_actual
  exact hn

#print axioms archiveScript_read
end KiwiLean.R412.BitWork
