import KiwiLean.R412.TerrainReady
import KiwiLean.R412.SocketOrientation

/-!
# R412: the physical assumptions after course orientation

All short and long edges use an internal start. Every colour
has a vertex. There is one distinct auxiliary point at every
vertex. Orientation affects none of the cardinality bounds
or the recovered sample labels.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

variable [Fintype E]

structure Grounded : Prop extends T.Ready where
  whole : H.Whole
  nonempty : Nonempty E
  separate : Function.Injective T.port
  colors : Function.Surjective T.sectors.tag
  first : ∀ e, H.junction (H.src e)

def auxiliary (x : X) := ∃ u, T.port u = x

omit [Fintype E] in
theorem auxiliary_port (u : V) : T.auxiliary (T.port u) := ⟨u,rfl⟩

namespace Grounded

variable {T} (P : T.Grounded)
include P

theorem incident (u : V) : ∃ f, H.meets f u := by
  have := P.nonempty
  exact P.whole.incident u

theorem named (u : V) :
    ∃ f t, t ∈ Set.Icc 0 (O.length f) ∧ H.Tip O.length f t u ∧
      F.send (T.port u) = O.atPos f t := by
  obtain ⟨f,h⟩ := P.incident u
  rcases h with rfl|rfl
  · exact ⟨_,_,⟨le_rfl,T.intrinsic.nn f⟩,.inl ⟨rfl,rfl⟩,T.start f⟩
  exact ⟨_,_,⟨T.intrinsic.nn f,le_rfl⟩,.inr ⟨rfl,rfl⟩,T.finish f⟩

theorem auxiliary_color (c : C) : ∃ x, T.auxiliary x ∧ T.tag x = c := by
  obtain ⟨u,rfl⟩ := P.colors c
  exact ⟨_,T.auxiliary_port u,T.peg u⟩

end Grounded

end Terrain
end Diagram
end KiwiLean.R412.Routing
