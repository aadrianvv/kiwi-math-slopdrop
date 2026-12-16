import KiwiLean.R412.HostTrial
import KiwiLean.R412.EdgeProjects
import KiwiLean.R412.TrackShield

/-!
# R412: the geometric witness through to a subdivided host

Combine support alignment, label projections, forest loading,
actual matrix feasibility, adaptive search and the trial layout.
The geometric inputs do not include an optimization solution,
partition sampler, accepted draw, anchor class, overlap bound,
per-label lift, layout or order. The initial geometric data and
the host incidence certificate are still hypotheses. The theorem
is an existence statement, not an algorithmic time bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation PrivateGrid

variable {X B L E : Type} {J I : Type*} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions} (S : N.Ports)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (P : R.Tracks) (H : R.LocalTests)
  {V V₀ E₀ : Type*} {Y F : Type} {H₀ : Diagram V₀ E₀} [Fintype V] {G : SimpleGraph V}
  [Fintype B] [Nonempty E] [Fintype Y]

variable {Z M : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype M]
  {f : Interpolation R.graph Z} {T : Host Z E} {U₀ : B → Type*}
  {A₀ : E → ProjectionAxis X R.D}

theorem Ports.from_geometry [Fintype F]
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
    H₀.Distortion G (Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) := by
  have hm' : Fintype.card E ≤ R.b := by exact_mod_cast H.edge_count
  have hb' : 1 ≤ R.b := Fintype.card_pos.trans_le hm'
  have sol := H.toChecks.solve H.connected htree (W.classes H (P.short H U X₀))
    folding hb' H.delta hw H.unit hm (Tracks.Anchors.count H) hm' hl Z₀ sites hag hj hz
    (fun e => P.projects H U K (hz e) (hi e))
  exact S.from_solved P H sol htree U K hδ g A hs ha (W.near H hδ) B₀ hV hu hb hd he ht hx hW

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
