import KiwiLean.R412.SectorTree
import KiwiLean.R412.TerrainReady

/-!
# R412: the true projected data on an incident star

A physical point always has an ordinary edge representation
inside the star of its observed label. Use that edge as the
exceptional index in the projection formula. This includes
points lying exactly at a vertex.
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

def vertex (c : C) (u : T.sectors.Nodes c) := F.send (T.port u.val)

def view (e : E) (x : X) := O.atPos e ((T.line e).t x)

theorem view_own (ht : t ∈ Set.Icc 0 (O.length e)) (hx : F.send x = O.atPos e t) :
    T.view e x = F.send x := by
  rw [view,T.coordinate (T.written _ ht hx),T.own hx ht,hx]

theorem view_other (ht : t ∈ Set.Icc 0 (O.length e)) (hx : F.send x = O.atPos e t)
    (hf : x ∈ T.core f) (hn : f ≠ e) :
    T.view f x = F.send (T.port (T.sectors.foot (T.tag x) f (H.src e))) := by
  rw [view,T.coordinate hf,T.read hf hx ht,rod,ite_eq_right hn.symm]
  exact T.sectors.pin_at T.intrinsic _ _ _

theorem projected {c : C} {J : Type*} {name : J → E}
    (N : T.sectors.Roster c name) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : T.tag x = c) :
    (N.tree w hw).Projected (T.vertex c) (F.send x) (fun i => T.view (name i) x) := by
  subst c
  obtain ⟨e,t,ht,hx⟩ := O.cover (F.send x)
  obtain ⟨i,rfl⟩ := N.all e (T.written _ ht hx)
  refine .inr ⟨i,T.view_own ht hx,?_⟩
  intro j hj
  change T.view (name j) x = _
  rw [T.view_other ht hx (N.active j) (fun h => hj (N.one h)),vertex,N.foot]
  rfl

end Terrain
end Diagram
end KiwiLean.R412.Routing
