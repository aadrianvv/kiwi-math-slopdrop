import KiwiLean.R412.SearchTerminalScriptRun
import KiwiLean.R412.SearchMetadataDeskGuard
/-! Direct composition on the transported Bins and source geometry,
without reconstructing irrelevant LP rows to evaluate a terminal tape. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
open scoped Classical
variable {n e l M N m k slots h v f j cap v' f' j' cap' z t p y gsize : ℕ} {B : Type} [DecidableEq B]
theorem deskRun_bins_exact (i : (Fin n⊕Fin z)≃Fin t)
    (scr : PanelForms.Script B (Fin e) v f j cap) (bscr : PanelForms.Script B (Fin e) v' f' j' cap')
    (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin scr.1.val→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (extra : ℕ) (extras : Bool×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    (W : Weights (Fin h) (Fin n)) (anchor : Fin h→Fin n) (Q : Bins (Fin n) (Fin e) (Fin scr.1.val))
    (hQS : Q.S=A.report.S) (hQD : Q.d=A.report.d)
    (hQW : ∀ i x,Q.w i x=weight W anchor A.report.d (Q.width i) x)
    (J : Blueprint (Fin n) (Fin e) (Fin bscr.1.val) (Fin p) (Fin z)) (rows : List (Fin n))
    (port : Fin e→Fin n→Bool×ℕ) (dist : Fin n→Fin n→ℕ×ℕ)
    (D : Diagram (Fin y) (Fin p)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin gsize)) (mt : Fin gsize→Fin n⊕Fin z)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hw : ∀ j,CertifiedTape (width j).1) (hm : ∀ i,CertifiedTape (mass i).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hT : ∀ x,(aux x).1=true↔x∈Q.aux)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read)
    (hn : Q.names=PanelForms.selector scr (fun x=>(tag x).1))
    (hr : ∀ j,(width j).1.read=Q.width j)
    (rMass : ∀ i,(mass i).1.read=W.mass i)
    (ha : ∀ i,(active i).1=true↔i∈W.labels)
    (hp : ∀ i x,(point i x).1=true↔x∈W.points i)
    (hz : ∀ i,(label i).1=anchor i)
    (hC : Q.C=100*b.1.read^2*(1+ampScale Δ.1.read M))
    (hB : Q.B=density M N e b.1.read Δ.1.read*K.1.read)
    (hlim : Q.limit=limit M N e l scr.1.val n extra b.1.read Δ.1.read K.1.read)
    (hk : CertifiedTape K.1) (hext : extras.1=true↔extra=Q.aux.card)
    (hJ : J.name=PanelForms.selector bscr (fun x=>(tag x).1))
    (hport : J.port=fun i x=>(port i x).1) (hDist : J.d=fun x y=>(dist x y).1) :
    (scriptRun i desk (panelTable bscr) w tag len score amp longer d width point active label mass
      b Δ K N extra extras paint forbid aux index draw grid port rows J.picks J.left J.right J.closed
      J.edges J.piece J.src J.dst dist J.size D u g mt).1.map
      (Option.map (fun p=>(p.1,p.2.read))) =
      (if extra=Q.aux.card ∧ Q.permit l M k=true then
        if Q.crowded A.colors A.grid then none else
          some (let F:=Frame.render J.edges J.piece J.src J.dst J.closed J.d J.size
            (fun e=>(Lane.ofDisplay (A.display J.port J.name J.picks) rows
              (10*b.1.read^2*A.report.S.amp*(ampScale Δ.1.read M)) e (J.left e) (J.right e) (J.closed e)).greedy J.d)
            (F.verify D u g mt n).map (fun q=>(F,q)))
       else some none) := by
  have H:=deskGuard_bins_exact scr w desk ok tag len score amp longer d width point active label mass
    b Δ K extra paint forbid aux index draw grid A W anchor Q hQS hQD hQW hL hd hw hm hP hY hT hg hdraw hS hD hn hr rMass ha hp hz hC hB hlim hk
  let check:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
  let order:=fun e=>scriptOrder rows (panelTable bscr) w tag len score amp longer d paint forbid port index draw grid
    (terminalOrderScale b amp Δ M) J.picks e (J.left e) (J.right e) (J.closed e) dist
  have Horder (e : Fin e) : (order e).1=(Lane.ofDisplay (A.display J.port J.name J.picks) rows
      (10*b.1.read^2*A.report.S.amp*(ampScale Δ.1.read M)) e (J.left e) (J.right e) (J.closed e)).greedy J.d := by
    unfold order
    rw [scriptOrder_exact bscr w tag len score amp longer d paint forbid port index draw grid A rows J.picks e
      (J.left e) (J.right e) (J.closed e) dist (terminalOrderScale b amp Δ M) hL hd hP hY hg hdraw hS hD,terminalOrderScale_read,hJ,hport,hDist]
    rw [show A.report.S.amp=amp.1.read from congrArg Signals.amp hS]
  have F:=terminalFinish_read i J.edges J.piece J.src J.dst J.closed order dist J.size n D u g mt
  unfold scriptRun terminalTry
  dsimp only
  rw [show check.1.1=Q.permit l M k from H.1,show check.2.1=Q.crowded A.colors A.grid from H.2]
  simp only [Bool.and_eq_true,hext]
  split
  · split
    · rfl
    · change some ((terminalFinish i J.edges J.piece J.src J.dst J.closed order dist J.size n D u g mt).1.map
        (fun p=>(p.1,p.2.read))) = _
      rw [F]
      simp only [Horder,←hDist]
  · rfl

#print axioms deskRun_bins_exact
end KiwiLean.R412.BitWork
