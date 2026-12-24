import KiwiLean.R412.SectorScheme
import KiwiLean.R412.CollarEnds
import KiwiLean.R412.TrackShield

/-!
# R412: calibrated seams pass every pin and collar test

Every pair in a mixed graph ball determines one and only one
physical edge. The two measured gaps are both large. On each
other incident direction the observed distance test forces a
literal pin tie, in both orientations.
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

omit [Fintype E] [Fintype X] in
theorem active (hl : T.atlas.graph.src l = T.tag x) : x ∈ T.core l.1.val :=
  Grounded.goes_to hl

theorem signal (hl : T.atlas.graph.src l = T.tag x) (h : P.scheme.remote l x) :
    T.signal l.1.val x := by
  change 10000*(d:ℝ) ≤ |(T.line l.1.val).ρ x - (T.line l.1.val).ρ (T.atlas.gate l)| at h
  rw [T.gate,T.gate_at hl] at h
  exact lt_of_lt_of_le (by linarith [T.unit]) h

theorem pinned [Fintype I] [Nonempty I] (hl : T.atlas.graph.src l = T.tag x)
    (h : P.scheme.remote l x) :
    P.scheme.plan.pinned (S := P.scheme.sheet) l x := by
  intro e he hne
  have hc : T.sectors.atNode (T.tag (T.atlas.gate l)) e := P.ready.incident_iff.mp he
  rw [show T.tag (T.atlas.gate l) = T.tag x from (T.atlas.gate_tag l).trans hl] at hc
  right
  change T.tied e x (T.atlas.gate l)
  rw [T.gate,T.gate_at hl]
  exact T.fixed_side l.1.property (active hl) hc hne (P.signal hl h)

theorem remote_pair (h : gd G x y ≤ 2*P.scheme.radius) (hn : T.tag x ≠ T.tag y)
    (hp : T.atlas.path x y (.single l)) :
    P.scheme.remote l x ∧ P.scheme.remote (T.atlas.rev l) x := by
  obtain ⟨e,_,h₁,h₂,hh⟩ := T.near_tags (by linarith [P.near h]) hn
  have he : l.1.val = e := T.sectors.far_name hn (active hp.1)
    (active (l := T.atlas.rev l) ((T.atlas.src_rev l).trans hp.2)) h₁ h₂
  subst e
  obtain ⟨ha,hb⟩ := hh x (by rw [gd_self]; linarith [T.unit,T.radius])
  have hg := P.ready.deep (active hp.1) hb ha
  have hleft : 10000*(d:ℝ) ≤ |(T.line l.1.val).ρ x -
      (T.line l.1.val).ρ (T.port (H.src l.1.val))| := by
    rw [show (T.line l.1.val).ρ (T.port (H.src l.1.val)) = 0 from (T.line _).start,sub_zero]
    exact hg.1.trans (le_abs_self _)
  have hright : 10000*(d:ℝ) ≤ |(T.line l.1.val).ρ x -
      (T.line l.1.val).ρ (T.port (H.dst l.1.val))| := by
    rw [abs_sub_comm]
    exact hg.2.trans (le_abs_self _)
  rcases l with ⟨e,b⟩
  cases b
  · exact ⟨hleft,hright⟩
  exact ⟨hright,hleft⟩

theorem collars : P.scheme.Collars := fun _ _ h hn _ hp => P.remote_pair h hn hp

theorem exterior : P.scheme.Exterior := by
  intro x y h hn a ha
  change G.Adj x y at h
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨_,_,_,_,hh⟩ := T.near_tags (x := x) (y := y)
    (by rw [gd_adj h]; linarith [T.unit,T.radius]) hn
  exact lt_trans (by linarith [P.large]) ((hh x (by rw [gd_self]; linarith [T.unit,T.radius])).1 u)

variable [Fintype I] [Nonempty I]

theorem pins : P.scheme.Pins := ⟨fun _ => T.auxiliary_port _,fun _ _ => P.pinned⟩

theorem together (h : gd G x y ≤ 2*P.scheme.radius) :
    P.scheme.plan.together (S := P.scheme.sheet) x y := by
  by_cases hn : T.tag x = T.tag y
  · exact .inl hn
  obtain ⟨l,hp⟩ := T.single (by linarith [P.near h]) hn
  have hr : T.atlas.path y x (.single (T.atlas.rev l)) :=
    ⟨(T.atlas.src_rev l).trans hp.2,(T.atlas.dst_rev l).trans hp.1⟩
  exact .inr ⟨l,hp,P.pinned hp.1 (P.remote_pair h hn hp).1,
    P.pinned hr.1 (P.remote_pair (by rwa [gd_sym]) (Ne.symm hn) hr).1⟩

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
