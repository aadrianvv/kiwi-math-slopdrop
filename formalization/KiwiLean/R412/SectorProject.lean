import KiwiLean.R412.Grounded
import KiwiLean.R412.SectorPort

/-!
# R412: observable positions for all auxiliary points

For a pin in the support, collapse it toward the cut using only
the finite star incidence table. Outside the support clamp it
to the start. In either case the true coordinate is unchanged,
including when a pin has several incident edges.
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

def portEnd (e : E) (u : V) :=
  if T.sectors.atNode (T.sectors.tag u) e then T.sectors.foot (T.sectors.tag u) e u else H.src e

def project (e : E) (x : X) :=
  if h : T.auxiliary x then T.port (T.portEnd e h.choose) else x

theorem end_meets (e : E) (u : V) : H.meets e (T.portEnd e u) := by
  unfold portEnd
  split
  · exact T.sectors.picks ..
  exact .inl rfl

theorem end_left (e : E) : T.portEnd e (H.src e) = H.src e := by
  have hh : T.sectors.atNode (T.sectors.tag (H.src e)) e := .inl rfl
  rw [portEnd,ite_eq_left hh,Sectors.foot,T.sectors.start]
  rfl

theorem end_right (e : E) : T.portEnd e (H.dst e) = H.dst e := by
  have hh : T.sectors.atNode (T.sectors.tag (H.dst e)) e := .inr rfl
  rw [portEnd,ite_eq_left hh,Sectors.foot,T.sectors.finish hh]
  rfl

theorem end_fixed (e : E) (u : V) : T.portEnd e (T.portEnd e u) = T.portEnd e u := by
  generalize he : T.portEnd e u = v
  have hh : H.meets e v := he ▸ T.end_meets e u
  rcases hh with rfl|rfl
  · exact T.end_left e
  exact T.end_right e

theorem outward_end (he : e ∉ S) {c : C} (hc : T.sectors.atNode c e)
    (hu : T.sectors.tag u = c) : T.portEnd e u = T.sectors.nearEnd c e := by
  rw [portEnd,hu,ite_eq_left hc]
  exact T.sectors.foot_local hu hc he

theorem foot_value (e : E) (c : C) (u : V) :
    (T.line e).t (T.port (T.sectors.foot c e u)) =
      H.pinValue (T.sectors.star c) O.length e u := by
  by_cases hh : H.leftOf (T.sectors.star c) e u
  · simp only [Sectors.foot,Sectors.opposite,pinValue,hh,not_true_eq_false,decide_false,
      Bool.false_eq_true,ite_false,ite_true]
    exact (T.line e).origin
  simp only [Sectors.foot,Sectors.opposite,pinValue,hh,not_false_eq_true,decide_true,ite_true,ite_false]
  exact (T.line e).finish

theorem end_value (hx : T.sectors.atNode (T.sectors.tag u) e) :
    (T.line e).t (T.port (T.portEnd e u)) =
      H.pinValue (T.sectors.star (T.sectors.tag u)) O.length e u := by
  rw [portEnd,ite_eq_left hx]
  exact T.foot_value ..

namespace Grounded

variable {T} (P : T.Grounded)
include P

theorem project_pin (e : E) (u : V) :
    T.project e (T.port u) = T.port (T.portEnd e u) := by
  have h := T.auxiliary_port u
  rw [project,dite_eq_left h,P.separate h.choose_spec]

theorem pin_value (e : E) (u : V) :
    (T.line e).t (T.port u) = (T.line e).t (T.port (T.portEnd e u)) := by
  by_cases hh : T.sectors.atNode (T.sectors.tag u) e
  · obtain ⟨f,t,ht,hf,hx⟩ := P.named u
    have hc : T.port u ∈ T.core e := by
      change T.sectors.atNode (T.tag _) e
      rwa [T.peg]
    have hm := T.position _ _ _ ht hx
    rw [T.peg] at hm
    rw [T.coordinate hc,T.read hc hx ht,T.peg,T.end_value hh]
    exact (T.sectors.acyclic _).rod_tip (T.sectors.mem_star.mpr hh)
      (T.sectors.mem_star.mpr hm) hf
  have hn : T.port u ∉ T.core e := by
    change ¬T.sectors.atNode (T.tag _) e
    rwa [T.peg]
  rw [portEnd,ite_eq_right hh]
  change T.axis e (clampCore (T.core e) (T.port (H.src e)) (T.port u)) = _
  rw [clampCore,ite_eq_right hn,← T.coordinate (T.left e)]

theorem projected_value (e : E) (x : X) : (T.line e).t (T.project e x) = (T.line e).t x := by
  by_cases h : T.auxiliary x
  · obtain ⟨u,rfl⟩ := h
    rw [P.project_pin,P.pin_value e u]
  rw [project,dite_eq_right h]

end Grounded

end Terrain
end Diagram
end KiwiLean.R412.Routing
