import KiwiLean.R412.TapeWitness
import KiwiLean.R412.EdgeProjects
import KiwiLean.R412.TrackShield

/-!
# R412: the tape guarantee from the projected geometric witness

No hidden feasibility or successful search premise. For the forest
matrix associated to the geometric input, an actual finite tape
succeeds with probability at least one half. Every successful output
is a valid trial with exactly its LP point and terminal tower.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X]
  [Nonempty E]

variable {Z M : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype M]
  {f : Interpolation R.graph Z} {T : Host Z E} {U₀ : B → Type*}
  {A₀ : E → ProjectionAxis X R.D}

theorem Program.of_geometry (P : R.Tracks) (H : R.LocalTests)
    (htree : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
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
    (x : X) : Program.Performs R x := by
  have hm' : Fintype.card E ≤ R.b := by exact_mod_cast H.edge_count
  have hb' : 1 ≤ R.b := Fintype.card_pos.trans_le hm'
  have G := data htree H.connected (W.classes H (P.short H U X₀))
    folding hb' H.delta hw H.unit hm (Tracks.Anchors.count H) hm' hl
  have Q : R.sheet.Transport f T :=
    R.plan.transport (S := R.sheet) (G := f) (axis := A₀) rfl Z₀.centered sites hag hj hz
    (fun e => P.projects H U K (hz e) (hi e))

  exact Program.performs H G Q x

end KiwiLean.R412.Routing.Scheme
