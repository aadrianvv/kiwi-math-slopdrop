import KiwiLean.R412.SearchPanelScripts
import KiwiLean.R412.SearchHostSockets
import KiwiLean.R412.SearchRawLP
import KiwiLean.R412.PrintedProgram
import KiwiLean.R412.CatalogueMenu

/-! A common concrete output menu and drawing plan. Their varying inputs
are a prepared row, a fixed-shape script, a fixed-host socket placement,
the source order, and its materialized BFS table. No hidden geometry,
infinite host metric, successful trial, or globally optimal program is an
argument. The full success transfer from a geometric trial is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Perturbation Perturbation.Exact Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X]
  {h D : ℕ} {b : Shape h} {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) {v e l cap : ℕ}
  (scr : PanelForms.Script b.Palette b.Cells v e l cap)

abbrev Pick := Fin scr.1.val
abbrev Test := Fin scr.1.val × Fin (Perturbation.levels (Fintype.card (b.Points (X := X)))+1)

def extra : b.Points (X := X) → Bool := Sum.elim (fun _ => false) (fun _ => true)
def feed (a : b.Cells) := (b.rowRuler g xs c D w.tag a).radial

def frozenSites (a : b.Cells) := (b.points xs).toFinset.filter fun x =>
  extra x=true ∨ x ∉ b.maskFrom w.tag a ∨
    ∃ r : b.RawRays, b.ends.src r=w.tag x ∧ a ≠ r.1.val ∧
      10000*(stepD (b := b) (D := D):ℚ) ≤ |w.feed r.1.val x - w.feed r.1.val (b.here r)|

def renderMenu : Menu (b.Points (X := X)) w.Label b.Cells (Test (X := X) scr) where
  names a := PanelForms.selector scr w.tag a.1
  width a := 2^a.2.val
  label u := u.2.2
  raw := w.feed
  forbidden := w.frozenSites
  D := stepD (b := b) (D := D)
  Δ := extent h
  extras := Fintype.card b.Nodes

/-- Finite source-independent advice; it is enough to store the socket
symbols and which pegs are genuine junctions. -/
structure SocketTable (p : Placement H₀ b) where
  peg : b.Cells → b.Nodes → Bool
  closed : b.Cells → Bool
  fromGap : p.split.Gap → b.Nodes ⊕ p.Fresh
  toGap : p.split.Gap → b.Nodes ⊕ p.Fresh

noncomputable def standardSockets (p : Placement H₀ b) : SocketTable p where
  peg e v := b.portBit (X := Unit) e (.inr v)
  closed e := b.junctionBit (b.ruledTo e)
  fromGap f := p.mark ((p.split.diagram.turn p.flip).src f)
  toGap f := p.mark ((p.split.diagram.turn p.flip).dst f)

/-- The drawing receives the stored source table, not a graph distance oracle.
All host-specific fields and their choices of unused names are static. -/
def renderPlanWith (p : Placement H₀ b) (sockets : SocketTable p) (edges : List b.Cells) (bank : ForestRead.Store (b.Points (X := X))) :
    Blueprint (b.Points (X := X)) b.Cells (Pick scr) p.split.Gap p.Fresh where
  port e := Sum.elim (fun _ => false) (sockets.peg e)
  name := PanelForms.selector scr w.tag
  picks := List.finRange _
  left a := (b.rowRuler g xs c D w.tag a).left
  right a := (b.rowRuler g xs c D w.tag a).right
  closed := sockets.closed
  edges := edges
  piece := p.install.edge
  src f := Sum.map Sum.inr id (sockets.fromGap f)
  dst f := Sum.map Sum.inr id (sockets.toGap f)
  d := ForestRead.read bank
  size := Fintype.card X

noncomputable def renderPlan (p : Placement H₀ b) := w.renderPlanWith scr p (standardSockets p)

theorem menu_legal (a : Test (X := X) scr) : ((w.renderMenu scr).names a).Legal :=
  PanelForms.selector_valid _ _ _

theorem mask_exact (o : X) (hx : ∀ x, x ∈ xs) (a : b.Cells) :
    w.frozenSites a=(w.scheme o).frozen w.feed extra a := by
  ext z
  have hz : z ∈ (b.points xs).toFinset := List.mem_toFinset.mpr (b.points_complete hx z)
  simp only [frozenSites,Scheme.frozen,mem_filter,hz,mem_univ,true_and]
  rfl

theorem render_metric (o : X) (hx : ∀ x, x ∈ xs) (p : Placement H₀ b) (e : List b.Cells) :
    (w.renderPlan scr p e (rowBank (b := b) (g := g) (c := c) (xs := xs) o).source.1).d = (w.scheme o).graph.dist := by
  let A := w.scheme o
  let q := fun i : TreeId (b := b) (X := X) =>
    member (rowRecords (b := b) (g := g) (c := c) (xs := xs) o) i.val
  have ha : Represents (b.augmented g c) A.graph := fun _ _ => Iff.rfl
  exact ForestRead.bank_source ha q (b.points xs) (b.points_complete hx)

#print axioms mask_exact
#print axioms render_metric
#print axioms menu_legal
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
