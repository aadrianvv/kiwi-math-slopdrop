import KiwiLean.R412.Grounded
import KiwiLean.R412.ChartWord

/-!
# R412: the directed atlas extracted from a finite terrain

Use the two names of each long edge as the opposite directed
links. Their source and target labels determine the name. A
short graph path can be scanned one edge at a time: prepend a
link or cancel its reverse, so every pair has a valid route.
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

abbrev Rays (S : Finset E) := {e : E // e ∉ S} × Bool

namespace Sectors

variable (P : H.Sectors S C) {c : C}

def base (H : Diagram V E) (l : Rays S) := if l.2 then H.dst l.1.val else H.src l.1.val

def back (l : Rays S) : Rays S := (l.1,!l.2)

def arcs : Links C (Rays S) :=
  ⟨fun l => P.tag (base H l),fun l => P.tag (base H (back l))⟩

theorem arcs_gap (l : Rays S) : P.arcs.src l ≠ P.arcs.dst l := by
  rcases l with ⟨e,b⟩
  cases b
  · exact P.outside e.val e.property
  exact (P.outside e.val e.property).symm

theorem goes (l : Rays S) : P.atNode (P.arcs.src l) l.1.val := by
  rcases l with ⟨e,b⟩
  cases b
  · exact .inl rfl
  exact .inr rfl

theorem arrives (l : Rays S) : P.atNode (P.arcs.dst l) l.1.val := P.goes (back l)

theorem equals {l m : Rays S} (ha : P.arcs.src l = P.arcs.src m)
    (he : l.1.val = m.1.val) : l = m := by
  rcases l with ⟨e,b⟩
  rcases m with ⟨f,d⟩
  have hh : e = f := Subtype.ext he
  subst f
  cases b <;> cases d
  · rfl
  · exact (P.outside e.val e.property ha).elim
  · exact (P.outside e.val e.property ha.symm).elim
  rfl

theorem arc_unique (l m : Rays S) (ha : P.arcs.src l = P.arcs.src m)
    (hb : P.arcs.dst l = P.arcs.dst m) : l = m := by
  apply P.equals ha
  exact P.far_name (P.arcs_gap l) (P.goes l) (P.arrives l)
    (by rw [ha]; exact P.goes m) (by rw [hb]; exact P.arrives m)

theorem comes (he : e ∉ S) (hc : P.atNode c e) :
    ∃ l : Rays S, P.arcs.src l = c ∧ l.1.val = e := by
  rcases hc with h|h
  · exact ⟨(⟨e,he⟩,false),h,rfl⟩
  exact ⟨(⟨e,he⟩,true),h,rfl⟩

theorem between {a b : C} (hn : a ≠ b) (he : e ∉ S) (ha : P.atNode a e) (hb : P.atNode b e) :
    ∃ l : Rays S, P.arcs.src l = a ∧ P.arcs.dst l = b ∧ l.1.val = e := by
  rcases ha with h|h <;> rcases hb with g|g
  · exact (hn (h.symm.trans g)).elim
  · exact ⟨(⟨e,he⟩,false),h,g,rfl⟩
  · exact ⟨(⟨e,he⟩,true),h,g,rfl⟩
  exact (hn (h.symm.trans g)).elim

end Sectors

namespace Terrain

variable (T : H.Terrain S C O F D R)

def atlas : Atlas X C (Rays S) where
  graph := T.sectors.arcs
  tag := T.tag
  rev := Sectors.back
  rev_rev := by intro l; simp [Sectors.back]
  src_rev := fun _ => rfl
  simple := T.sectors.arc_unique
  gate l := T.port (Sectors.base H l)
  gate_tag l := T.peg _

theorem gate (l : Rays S) : T.atlas.gate l = T.port (Sectors.base H l) := rfl

theorem gate_at {l : Rays S} {c : C} (h : T.atlas.graph.src l = c) :
    Sectors.base H l = T.sectors.nearEnd c l.1.val := by
  subst c
  rcases l with ⟨e,b⟩
  cases b
  · exact (ite_eq_left (show T.sectors.tag (H.src e.val) = T.sectors.tag (H.src e.val)
      from rfl)).symm
  exact (ite_eq_right (T.sectors.outside e.val e.property)).symm

variable [Fintype E]

theorem single (h : gd G x y ≤ R+1) (hne : T.tag x ≠ T.tag y) :
    ∃ l : Rays S, T.atlas.path x y (.single l) := by
  obtain ⟨e,he,h₁,h₂,_⟩ := T.near_tags h hne
  obtain ⟨l,hl,hr,_⟩ := T.sectors.between hne he h₁ h₂
  exact ⟨l,hl,hr⟩

theorem paths (x y : X) : ∃ p, T.atlas.path x y p := by
  suffices hh : ∀ a b, G.Walk a b → ∃ p, T.atlas.path a b p from
    hh _ _ (T.connected x y).some
  intro a b w
  induction w with
  | nil => exact ⟨.stay,rfl⟩
  | @cons a v b h _ ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases hn : T.tag a = T.tag v
    · refine ⟨p,?_⟩
      change p.valid T.atlas.graph (T.tag a) (T.tag b)
      rw [hn]; exact hp
    obtain ⟨l,hl⟩ := T.single (by rw [gd_adj h]; linarith [T.unit,T.radius]) hn
    exact ⟨_,Atlas.prepend_valid hl hp⟩

end Terrain
end Diagram
end KiwiLean.R412.Routing
