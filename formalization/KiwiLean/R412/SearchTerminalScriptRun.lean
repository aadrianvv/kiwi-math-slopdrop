import KiwiLean.R412.SearchTerminalScriptGuard
import KiwiLean.R412.SearchTerminalScriptOrders
import KiwiLean.R412.SearchTerminalFinish

/-! Composition of the physical menu and blueprint scripts with the
actual guard, lane orders, submitted frame, and full numerical verifier.
The result preserves retry vs rejection and never selects a successful
candidate by an existential search. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
open scoped Classical
variable {n e l M N m k slots a a' h v f j cap v' f' j' cap' z t p y gsize : ℕ} {B : Type} [DecidableEq B]

def scriptRun (i : (Fin n⊕Fin z)≃Fin t)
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
    (D : Diagram (Fin y) (Fin p)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin gsize)) (mt : Fin gsize→Fin n⊕Fin z) :
    PrivateGrid.Guarded (Frame (Fin n⊕Fin z) (Fin p)×Fraction)×ℕ :=
  let check:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
  let scale:=terminalOrderScale b amp Δ M
  let order:=fun e=>scriptOrder rows blue w tag len score amp longer d paint forbid port index draw grid scale
      picks e (left e) (right e) (closed e) dist
  terminalTry extras check.1 check.2 (terminalFinish i edges piece src dst closed order dist size n D u g mt)

theorem scriptRun_exact (i : (Fin n⊕Fin z)≃Fin t)
    (scr : PanelForms.Script B (Fin e) v f j cap) (bscr : PanelForms.Script B (Fin e) v' f' j' cap')
    (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin scr.1.val→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (extra : ℕ) (extras : Bool×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    {L : Type} {q : Fin e→ℕ} (T : Tables (Fin n) (Fin h) L (Fin e) N m q)
    (Z : Menu (Fin n) (Fin h) (Fin e) (Fin scr.1.val)) (U : Finset (Fin n))
    (J : Blueprint (Fin n) (Fin e) (Fin bscr.1.val) (Fin p) (Fin z))
    (port : Fin e→Fin n→Bool×ℕ) (dist : Fin n→Fin n→ℕ×ℕ)
    (D : Diagram (Fin y) (Fin p)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin gsize)) (mt : Fin gsize→Fin n⊕Fin z)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hw : ∀ j,CertifiedTape (width j).1) (hm : ∀ i,CertifiedTape (mass i).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hT : ∀ x,(aux x).1=true↔x∈U)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read)
    (hn : Z.names=PanelForms.selector scr (fun x=>(tag x).1))
    (hr : ∀ j,(width j).1.read=Z.width j)
    (rMass : ∀ i,(mass i).1.read=T.labels.mass i)
    (ha : ∀ i,(active i).1=true↔i∈T.labels.labels)
    (hp : ∀ i x,(point i x).1=true↔x∈T.labels.points i)
    (hz : ∀ i,(label i).1=Z.label i)
    (hb : b.1.read=T.b) (hΔ : Δ.1.read=Z.Δ) (hK : K.1.read=T.K) (hk : CertifiedTape K.1)
    (he : extra=Z.extras) (hext : extras.1=true↔Z.extras=U.card)
    (hJ : J.name=PanelForms.selector bscr (fun x=>(tag x).1))
    (hport : J.port=fun i x=>(port i x).1) (hDist : J.d=fun x y=>(dist x y).1) :
    (scriptRun i (panelTable scr) (panelTable bscr) w tag len score amp longer d width point active label mass
      b Δ K N extra extras paint forbid aux index draw grid port T.vertices J.picks J.left J.right J.closed
      J.edges J.piece J.src J.dst dist J.size D u g mt).1.map
      (Option.map (fun p=>(p.1,p.2.read))) =
      (Z.tryGrid T U A.report A.colors A.grid).map (fun r=>r.bind (J.examine Z T D u g mt)) := by
  have H:=scriptGuard_exact scr w tag len score amp longer d width point active label mass
    b Δ K extra paint forbid aux index draw grid A T Z U hL hd hw hm hP hY hT hg hdraw hS hD hn hr rMass ha hp hz hb hΔ hK hk he
  let check:=scriptGuard (panelTable scr) w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
  let order:=fun e=>scriptOrder T.vertices (panelTable bscr) w tag len score amp longer d paint forbid port index draw grid
    (terminalOrderScale b amp Δ M) J.picks e (J.left e) (J.right e) (J.closed e) dist
  exact terminalTryFinish_read i J Z T U A.report A.colors A.grid D u g mt extras check.1 check.2 order dist
    hext H.1 H.2
    (fun e=>scriptOrder_blueprint bscr w tag len score amp longer d paint forbid port index draw grid A J Z T dist b Δ e hL hd hP hY hg hdraw hS hD hJ hport hDist hb hΔ)
    (fun x y=>congrFun (congrFun hDist.symm x) y)

#print axioms scriptRun_exact
end KiwiLean.R412.BitWork
