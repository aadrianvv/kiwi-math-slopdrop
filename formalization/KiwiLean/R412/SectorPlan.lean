import KiwiLean.R412.SectorAtlas
import KiwiLean.R412.SectorTie
import KiwiLean.R412.StarSupport

/-!
# R412: the actual chart-word plan

Short names come from a cluster's intact tree. The long name
for a directed link is the physical edge itself. A projection
changes only auxiliary vertices. On a given long coordinate,
all gates with the same initial label project to the same pin.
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

namespace Grounded

variable {T} (P : T.Grounded) {l m : Rays S} {c : C}

def plan : StarPlan T.atlas E where
  short c := S.filter (T.sectors.atNode c)
  long l := l.1.val
  project := T.project
  reverse _ := rfl
  flat l m h := by
    have hu : T.sectors.atNode (T.atlas.graph.src l) l.1.val := T.sectors.goes l
    have hv : T.sectors.tag (Sectors.base H m) = T.atlas.graph.src l := h.symm
    rw [T.gate,T.gate,P.project_pin,P.project_pin,
      T.outward_end l.1.property hu (u := Sectors.base H l) rfl,
      T.outward_end l.1.property hu hv]

theorem short_iff :
    e ∈ P.plan.short c ↔ e ∈ S ∧ T.sectors.atNode c e := mem_filter

theorem long (l : Rays S) : P.plan.long l = l.1.val := rfl

theorem project (e : E) (x : X) : P.plan.project e x = T.project e x := rfl

omit [Fintype E] in
theorem goes_to (h : T.atlas.graph.src l = c) : T.sectors.atNode c l.1.val :=
  h ▸ (show T.sectors.atNode (T.atlas.graph.src l) l.1.val from T.sectors.goes l)

theorem outgoing_iff :
    l ∈ StarData.outgoing T.atlas c ↔ T.atlas.graph.src l = c :=
  mem_filter.trans (and_iff_right (mem_univ l))

theorem right_name (hl : l ∈ StarData.outgoing T.atlas c) :
    T.sectors.atNode c (P.plan.long l) :=
  goes_to (outgoing_iff.mp hl)

theorem one (c : C) : Set.InjOn P.plan.long ↑(StarData.outgoing T.atlas c) := by
  intro l hl m hm h
  exact T.sectors.equals ((outgoing_iff.mp hl).trans (outgoing_iff.mp hm).symm) h

theorem fresh (l : Rays S) (c : C) : P.plan.long l ∉ P.plan.short c :=
  fun h => l.1.property (P.short_iff.mp h).1

theorem names (c : C) (e : E) :
    (e ∈ P.plan.short c ∨ ∃ l ∈ StarData.outgoing T.atlas c, P.plan.long l = e) ↔
      T.sectors.atNode c e := by
  constructor
  · rintro (he|⟨l,hl,rfl⟩)
    · exact (P.short_iff.mp he).2
    exact P.right_name hl
  intro he
  by_cases hh : e ∈ S
  · exact .inl (P.short_iff.mpr ⟨hh,he⟩)
  obtain ⟨l,hl,hh⟩ := T.sectors.comes hh he
  exact .inr ⟨l,outgoing_iff.mpr hl,hh⟩

theorem incident_iff : P.plan.incident x e ↔ x ∈ T.core e := P.names (T.tag x) e

end Grounded

end Terrain
end Diagram
end KiwiLean.R412.Routing
