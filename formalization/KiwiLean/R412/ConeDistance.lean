import KiwiLean.R412.AverageLayers

/-!
# R412: the executable distance layer of the integral star decomposition

The graph is a Boolean adjacency matrix. The program expands an actual
finite ball once per breadth-first step. It does not recursively test
existence of walks. Distances in a disconnected induced subproblem are
zero on unreachable pairs, as in the graph library.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run

abbrev Adj (X : Type*) := X → X → Bool

def Represents {X : Type*} (g : Adj X) (G : SimpleGraph X) : Prop :=
  ∀ x y, g x y = true ↔ G.Adj x y

variable {X : Type*} [DecidableEq X] (g : Adj X)

def restrict (U : Finset X) : Adj X :=
  fun x y => decide (x ∈ U ∧ y ∈ U ∧ g x y = true)

variable [Fintype X]

def ball (o : X) : ℕ → Finset X
  | 0 => {o}
  | t+1 =>
    let S := ball o t
    univ.filter fun x => x ∈ S ∨ ∃ y ∈ S, g x y = true

def least (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0

def rank (o x : X) :=
  least ((range (Fintype.card X+1)).filter fun i => x ∈ ball g o i)

variable {g} {G : SimpleGraph X} {o x : X} {U : Finset X} {t : ℕ}

namespace Represents
variable (H : Represents g G)
include H

omit [Fintype X] in
lemma portion_ok (U : Finset X) : Represents (restrict g U) (portion G U) := by
  intro x y
  simp only [restrict,decide_eq_true_eq,H x y]
  rfl

theorem inside (x o : X) (t : ℕ) :
    x ∈ ball g o t ↔ G.Reachable x o ∧ G.dist x o ≤ t := by
  induction t generalizing x with
  | zero =>
    rw [ball,mem_singleton]
    refine ⟨fun h => h ▸ ⟨.rfl,by simp⟩,fun h => ?_⟩
    by_contra hn
    obtain ⟨y,_,_,he⟩ := walk_parent h.1 hn
    omega
  | succ t ih =>
    simp only [ball,mem_filter]
    refine ⟨?_,fun h => ⟨mem_univ _,?_⟩⟩
    · rintro ⟨_,hx|⟨y,hy,ha⟩⟩
      · obtain ⟨hc,hd⟩ := (ih x).mp hx
        exact ⟨hc,Nat.le.step hd⟩
      obtain ⟨hc,hd⟩ := (ih y).mp hy
      have hh := (H x y).mp ha
      exact ⟨hh.reachable.trans hc,(one_step o hh).trans (Nat.succ_le_succ hd)⟩
    by_cases hn : x = o
    · left
      apply (ih x).mpr
      exact ⟨h.1,by rw [hn,dist_self]; omega⟩
    obtain ⟨y,ha,hy,he⟩ := walk_parent h.1 hn
    exact .inr ⟨y,(ih y).mpr ⟨hy,by omega⟩,(H x y).mpr ha⟩

theorem full (x o : X) : x ∈ ball g o (Fintype.card X) ↔ G.Reachable x o := by
  rw [H.inside]
  refine and_iff_left_of_imp fun h => ?_
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  exact hp ▸ (p.isPath_of_length_eq_dist hp).length_lt.le

theorem dist_eq (x o : X) : rank g o x = G.dist x o := by
  let S := (range (Fintype.card X+1)).filter fun i => x ∈ ball g o i
  change least S = _
  by_cases hc : G.Reachable x o
  · have hn := ((H.inside x o _).mp ((H.full x o).mpr hc)).2
    have hh : G.dist x o ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hn),(H.inside ..).mpr ⟨hc,le_rfl⟩⟩
    have h : S.Nonempty := ⟨_,hh⟩
    rw [least,dite_eq_left h]
    exact le_antisymm (min'_le _ _ hh)
      (((H.inside ..).mp (mem_filter.mp (min'_mem _ h)).2).2)
  have he : ¬S.Nonempty := by
    rintro ⟨i,hi⟩
    exact hc ((H.inside ..).mp (mem_filter.mp hi).2).1
  rw [least,dite_eq_right he]
  exact (SimpleGraph.dist_eq_zero_of_not_reachable hc).symm

#print axioms inside
#print axioms dist_eq
end Represents
end KiwiLean.R412.Stretch.Cone.Run
