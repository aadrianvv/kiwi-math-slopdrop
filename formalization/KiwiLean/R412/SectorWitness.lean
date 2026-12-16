import KiwiLean.R412.SectorTests
import KiwiLean.R412.SectorBalance
import KiwiLean.R412.TapeGeometry

/-!
# R412: from a calibrated terrain to actual solver tapes

The site roster labels the anchors directly. The cut trees give
transport, every constrained graph step sweeps its interval,
and all forced ties respect the real positions. No geometric
soundness condition on the compiled scheme is needed here.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {I : Type} {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

namespace Plot

variable {T} (P : T.Plot I) [Fintype X] {l m : Rays S} {c : C}

variable [Fintype I] [Nonempty I]

def anchors : P.tracks.Anchors where
  index := Equiv.refl _
  placed _ := rfl
  belongs := P.rail.site_mem

omit [Fintype I] [Nonempty I] in
theorem agreement (e : E) : P.scheme.ruler e =
    (P.rail.sites e).ruler (P.scheme.ruler e).paired (P.scheme.ruler e).tied
      (P.scheme.ruler e).norm_ge := rfl

omit [Fintype I] [Nonempty I] in
theorem jumps (e : E) (x y : X) (h : (P.scheme.ruler e).paired.Adj x y) :
    |(T.line e).t x - (T.line e).t y| ≤ 1 :=
  (T.true_step h.2.1 h.2.2 h.1).1

omit [Fintype I] [Nonempty I] in
theorem tied (e : E) (x y : X) (h : (P.scheme.ruler e).tied x y) :
    (T.line e).t x = (T.line e).t y := P.ready.equal h

omit [Fintype I] [Nonempty I] in
theorem sweep (e : E) (x : X) (hx : x ∈ P.scheme.support e) (y : X)
    (hy : y ∈ P.scheme.support e) (h : P.scheme.graph.Adj x y) :
    ∀ q ∈ Set.Ioc ((T.line e).t x) ((T.line e).t y), O.atPos e q ∈ F.arc x y :=
  (T.true_step (P.member.mp hx) (P.member.mp hy) h).2

variable [Nonempty E] [DecidableEq X] [MeasurableSpace Y] [BorelSpace Y]

theorem tapes {M : Type*} [Fintype M] (folding : Tracks F O d M)
    (hm : Fintype.card M ≤ P.b) (htree : TreeList G P.trees P.W)
    (hw : 1 ≤ P.W) (x : X) : Scheme.Program.Performs P.scheme x :=
  Scheme.Program.of_geometry P.tracks P.tests htree P.pins P.collars P.anchors P.exterior
    folding hw hm T.inverse P.ready.projections P.rail.sites P.agreement P.jumps P.tied P.sweep x

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
