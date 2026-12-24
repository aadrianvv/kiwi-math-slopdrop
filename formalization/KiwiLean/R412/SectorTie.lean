import KiwiLean.R412.SectorSignal
import KiwiLean.R412.SectorProject

/-!
# R412: the zero tests in an observable ruler

A rigid vertex has an endpoint specified by a port name, or by
a large measured gap on a different incident long edge. Tie
any two points rigid at the same endpoint. These tests use no
physical interval positions, but imply equality of the true
coordinates.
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

def rigid (e : E) (x : X) (v : V) :=
  (∃ u, T.port u = x ∧ T.portEnd e u = v) ∨
    ∃ f ∉ S, f ≠ e ∧ x ∈ T.core e ∧ x ∈ T.core f ∧ T.signal f x ∧
      T.portEnd e (T.sectors.nearEnd (T.tag x) f) = v

def tied (e : E) (x y : X) := ∃ v, T.rigid e x v ∧ T.rigid e y v

theorem rigid_tip (h : T.rigid e x v) : H.meets e v := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩ <;> exact T.end_meets ..

theorem port_tied (e : E) (u : V) :
    T.tied e (T.port u) (T.port (T.portEnd e u)) :=
  ⟨_,.inl ⟨_,rfl,rfl⟩,.inl ⟨_,rfl,T.end_fixed _ _⟩⟩

theorem fixed_side (he : e ∉ S) (hx : x ∈ T.core e) (hf : x ∈ T.core f)
    (hn : f ≠ e) (h : T.signal e x) :
    T.tied f x (T.port (T.sectors.nearEnd (T.tag x) e)) :=
  ⟨_,.inr ⟨e,he,hn.symm,hf,hx,h,rfl⟩,.inl ⟨_,rfl,rfl⟩⟩

theorem signal_tied (he : e ∉ S) (hx : x ∈ T.core e) (hf : x ∈ T.core f)
    (hn : f ≠ e) (h : T.signal e x) :
    ∃ u, H.meets f u ∧ T.tied f x (T.port u) :=
  ⟨_,T.end_meets f (T.sectors.nearEnd (T.tag x) e),_,.inr ⟨e,he,hn.symm,hf,hx,h,rfl⟩,.inl ⟨_,rfl,T.end_fixed _ _⟩⟩

namespace Grounded

variable {T} (P : T.Grounded)
include P

theorem rigid_value (h : T.rigid e x v) : (T.line e).t x = (T.line e).t (T.port v) := by
  rcases h with ⟨u,rfl,rfl⟩|⟨f,hf,hn,h₁,h₂,hh,rfl⟩
  · exact P.pin_value _ _
  have hv := T.near_tag (show T.sectors.atNode (T.tag x) f from h₂)
  have he : T.sectors.atNode (T.sectors.tag (T.sectors.nearEnd (T.tag x) f)) e :=
    by rw [hv]; exact h₁
  rw [T.end_value he,hv]
  exact T.signal_other hf h₂ h₁ hn.symm hh

theorem equal (h : T.tied e x y) : (T.line e).t x = (T.line e).t y := by
  obtain ⟨_,hx,hy⟩ := h
  exact (P.rigid_value hx).trans (P.rigid_value hy).symm

theorem substitutes (e : E) (x : X) : T.project e x = x ∨ T.tied e x (T.project e x) := by
  by_cases h : T.auxiliary x
  · obtain ⟨u,rfl⟩ := h
    exact .inr (by rw [P.project_pin]; exact T.port_tied _ _)
  exact .inl (by rw [project,dite_eq_right h])

theorem projected_end (e : E) (hx : T.auxiliary x) :
    ∃ u, H.meets e u ∧ T.project e x = T.port u := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,T.end_meets _ _,P.project_pin _ _⟩

end Grounded

end Terrain
end Diagram
end KiwiLean.R412.Routing
