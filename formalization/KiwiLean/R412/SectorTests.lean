import KiwiLean.R412.SectorSides
import KiwiLean.R412.SectorIncidence
import KiwiLean.R412.SectorFlats
import KiwiLean.R412.SectorPins

/-!
# R412: all local tests are forced by calibrated terrain

Combine incidence, supported halo walks, radial ties, mixed
collars, and the gate-side checks on the literal chart words.
No geometric input is taken from a solved matrix or a random
draw. In particular these checks hold before optimization.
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

theorem checks : P.scheme.Checks :=
  ⟨P.gates,P.auxiliary,P.sides,T.paths,P.cap⟩

theorem tests : P.scheme.LocalTests where
  toChecks := P.checks
  connected := T.connected
  incidence := P.incidence
  situated := P.situated
  flats := P.flats
  delta := P.delta
  unit := by change 1 ≤ d; exact_mod_cast T.unit
  norm _ := rfl
  near _ _ h := P.together h
  coarse _ _ h _ hx hy := T.short_span (P.member.mp hx) (P.member.mp hy) (P.near h)
  paired _ _ h _ hx hy := ⟨h,P.member.mp hx,P.member.mp hy⟩

theorem calibrated :
    P.scheme.LocalTests ∧ P.scheme.Pins ∧ P.scheme.Collars ∧ P.scheme.Exterior ∧
      Nonempty P.scheme.Tracks := ⟨P.tests,P.pins,P.collars,P.exterior,⟨P.tracks⟩⟩

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
