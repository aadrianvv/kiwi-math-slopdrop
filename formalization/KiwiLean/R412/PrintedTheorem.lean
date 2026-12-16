import KiwiLean.R412.GreedyHost
import KiwiLean.R412.PrintedSize

/-!
# R412: the solver returns a finite list representation on actual tapes

This specializes the executable Blueprint.solve to the sheets and
linkages of the geometry. The approximation bound uses the original
source size. The matrix and geometric realization assumptions are
explicit. They are proof witnesses, not arguments of Blueprint.solve.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact PrivateGrid

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

variable {Z M : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype M]
  {f : Interpolation R.graph Z} {T : Host Z E} {U₀ : B → Type*}
  {A₀ : E → ProjectionAxis X R.D}

variable [DecidableEq B] [DecidableEq E] [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

theorem Ports.printed (x : X) (o : List E) (ho : ∀ e, e ∈ o)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu' : ∀ x, u x = true ↔ R.aux x) {r : List C.Pick} (hr' : ∀ a, a ∈ r)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (hδ : Coarse.delta R.b ≤ R.Δ) {axis : C.Axes} (g : Stops axis (S.roads P H))
    (A : Augmentation G R.graph) (hs : G.Connected)
    (ha : ∀ x y, G.Adj x y → R.graph.Adj (A.inc x) (A.inc y))
    (W : P.Anchors) (X₀ : R.Exterior)
    (folding : Routing.Tracks f T R.D M)
    (hw : 1 ≤ R.W) (hm : Fintype.card M ≤ R.b)
    (hl : ∀ x y, dist (f.send x) (f.send y) ≤ 5 → gd R.graph x y ≤ R.D)
    (Z₀ : R.plan.Projections T A₀ f.send U₀)
    (sites : ∀ e, (A₀ e).Sites (R.steps e))
    (hag : ∀ e, R.ruler e =
      (sites e).ruler (R.ruler e).paired (R.ruler e).tied (R.ruler e).norm_ge)
    (hj : ∀ e x y, (R.ruler e).paired.Adj x y → |(A₀ e).t x - (A₀ e).t y| ≤ 1)
    (hz : ∀ e x y, (R.ruler e).tied x y → (A₀ e).t x = (A₀ e).t y)
    (hi : ∀ e, ∀ x ∈ R.support e, ∀ y ∈ R.support e, R.graph.Adj x y →
      ∀ q ∈ Set.Ioc ((A₀ e).t x) ((A₀ e).t y), T.atPos e q ∈ f.arc x y)
    (B₀ : Linkage (S.roads P H) H₀ Y F)
    {h p : ℕ} (hV : 2 ≤ Fintype.card V) (hu : Fintype.card X ≤ Fintype.card V + h)
    (hb : R.b ≤ h) (hd : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p) :
    let J₀ := B₀.sockets.blueprint (Fintype.card V) o r
    let execute := fun w : R.RoundTape => J₀.solve (C.menu raw u) R.tables
      (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc) x (Program.pos R x) w
    let bad := fun w => execute w = none
    prob bad ≤ 7/8 ∧ (∃ t : ℝ, HasSum (rejectPrefix bad) t ∧ t ≤ 8) ∧
    ∀ w y, execute w = some y → y.Bounded (Fintype.card X) ∧
      Certified H₀ G (Sum.inl ∘ A.inc)
        (2*Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) y := by
  intro J₀ execute bad
  have heq : bad = fun w => C.roll raw u x w = none := by
    funext w
    exact propext (J₀.solve_none (C.menu raw u) R.tables
      (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc) x (Program.pos R x) w)
  obtain ⟨hb₀,hc₀,hh⟩ := S.from_roll P H x o ho hr hu' hr' htree U K hδ g A hs ha W X₀
    folding hw hm hl Z₀ sites hag hj hz hi B₀ hV hu hb hd he ht hx hW
  rw [heq]
  refine ⟨hb₀,hc₀,fun w y hy => ?_⟩
  obtain ⟨s,h',rfl⟩ := (J₀.solve_some (C.menu raw u) R.tables
    (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc) x (Program.pos R x)
    w y).mp hy
  obtain ⟨_,_,_,_,_,_,_,_,_,sk,ord,hcert⟩ := hh w s h'
  refine ⟨?_,hcert⟩
  have hc := Fintype.card_le_of_injective A.inc A.left.injective
  exact Frame.size o B₀.sockets.piece J₀.src J₀.dst J₀.closed R.graph H.connected
    (Fintype.card V) hc (J₀.orders (C.menu raw u) R.tables s)
    (fun e => ord e ▸ sk.distinct e) hcert.2.1

#print axioms Ports.printed
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
