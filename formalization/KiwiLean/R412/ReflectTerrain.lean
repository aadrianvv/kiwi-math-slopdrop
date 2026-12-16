import KiwiLean.R412.TerrainReady
import KiwiLean.R412.ReflectSectors
import KiwiLean.R412.ReflectMetric

/-!
# R412: reflection of all terrain hypotheses

Orienting a pendant edge changes neither the chosen label nor
the selected mark. Reverse only the physical parameter and the
two side rules on that edge. The finite halo is then rebuilt
from the same support by the usual argument.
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
  {u v : V} {s t : ℝ} {a : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

variable [Fintype E]

variable (b : E → Bool)

def reorient : (H.turn b).Terrain S C (T.intrinsic.reorient b) F D R where
  sectors := T.sectors.turn b
  tag := T.tag
  port := T.port
  peg := T.peg
  mark := T.mark
  time e := mirror b O.length e (T.time e)
  intrinsic := T.intrinsic.orient b
  connected := T.connected
  unit := T.unit
  radius := T.radius
  inverse := T.inverse
  seam e he := by
    obtain ⟨hl,hr,hh⟩ := T.seam e he
    change 10 < _ ∧ _ + 10 < O.length e ∧ reflected b O e _ = _
    rw [reflected,mirror_twice]
    refine ⟨?_,?_,hh⟩ <;> unfold mirror <;> split <;> linarith
  position x e t ht hx := (T.sectors.turn_node b).mpr
    (T.position _ _ _ (mirror_closed b ht) hx)
  orientation e he x t ht hx := by
    have hh := T.orientation e he x _ (mirror_closed b ht) hx
    cases hb : b e
    · simpa only [mirror,turn,Sectors.turn,hb,Bool.false_eq_true,ite_false] using hh
    simp only [mirror,turn,Sectors.turn,hb,ite_true] at hh ⊢
    exact ⟨fun h => hh.2 (by linarith),fun h => hh.1 (by linarith)⟩
  mixed x := by
    rcases T.mixed x with hh|⟨f,hf,hh⟩
    · exact .inl hh
    refine .inr ⟨f,hf,fun y hy => ?_⟩
    obtain ⟨⟨s,hs,hh⟩,hp⟩ := hh _ hy
    refine ⟨⟨_,mirror_open b hs,?_⟩,hp⟩
    change F.send y = reflected b O f (mirror b O.length f s)
    rwa [reflected,mirror_twice]

theorem Ready.reorient {T : H.Terrain S C O F D R} (h : T.Ready) :
    (T.reorient b).Ready := ⟨h.far,h.close⟩

theorem reorient_core (e : E) : (T.reorient b).core e = T.core e := by
  exact Set.ext fun _ => T.sectors.turn_node b

end Terrain
end Diagram
end KiwiLean.R412.Routing
