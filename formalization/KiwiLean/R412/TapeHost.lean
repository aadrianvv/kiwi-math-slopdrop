import KiwiLean.R412.TapeGeometry
import KiwiLean.R412.TapeInstall

/-!
# R412: actual finite tapes to actual fixed-host layouts

Both random stages have success probability at least one half.
The terminal point and tower of the first stage are retained
for the second. Its guarantee holds for every valid choice of
padded series, including ties. These are row-inspection and
resampling bounds, not a bit-time theorem for the whole algorithm.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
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

theorem Ports.from_tapes (x : X)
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
    Program.Performs R x ∧
    ∀ u s, Program.run R x u = some s → s.charge ≤ Program.limit R ∧
      ∃ V₁ : R.Trial, Program.Denotes R s V₁ ∧
        Nonempty (Series V₁.D (levels (Fintype.card X)) R.M) ∧
        ∀ W : Series V₁.D (levels (Fintype.card X)) R.M,
          let rejected := V₁.crowded W (C.jobs V₁ H) C.radius
          2 * PrivateGrid.mass rejected ≤ Fintype.card (Grid X E R.b) ∧
          (∃ t : ℝ, HasSum (rejectPrefix rejected) t ∧ t ≤ 2) ∧
          (∃ σ, ¬rejected σ) ∧
          ∀ σ, ¬rejected σ → ∃ (D : C.Choice V₁ H W σ) (Z : E → Course X),
            Skeleton D (S.roads P H) Z ∧
            InstalledOn (R := R) H₀ F A Z
              (Polylog.factor h p * R.D * Real.log (2*(Fintype.card V:ℝ))^(p+28)) := by
  have hp := Program.of_geometry P H htree U K W X₀ folding hw hm hl Z₀ sites hag hj hz hi x
  refine ⟨hp,fun u s hs' => ?_⟩
  obtain ⟨hc,V₁,hv⟩ := hp.output _ _ hs'
  refine ⟨hc,V₁,hv,V₁.partitions H,fun V₂ => ?_⟩
  obtain ⟨h₁,h₂⟩ := V₁.assignment_grid H U V₂ (C.jobs V₁ H) C.radius C.radius_one
  obtain ⟨σ,hσ,_⟩ := V₁.grid_exists V₂ (C.jobs V₁ H) C.radius H U C.radius_one
  exact ⟨h₁,h₂,⟨σ,hσ⟩,fun τ hτ => S.install_draw P H V₁ V₂ τ hτ htree U K hδ g A hs ha
    (W.near H hδ) B₀ hV hu hb hd he ht hx hW⟩

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
