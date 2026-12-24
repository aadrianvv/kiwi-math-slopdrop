import KiwiLean.R412.ConeDistance
import KiwiLean.R412.AverageJoin

/-!
# R412: the executable record of the recursive tree algorithm

Joining two pieces records the actual bridge. A mark records one
large center split without changing adjacency. Thus the size of the
record counts the recursive work, not merely the final tree edges.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X : Type*}

inductive Result (X : Type*) where
  | leaf
  | join (a b : Result X) (y z : X)
  | mark (a : Result X)

namespace Result

def steps : Result X → ℕ
  | .leaf => 1
  | .join a b _ _ => a.steps+b.steps+1
  | .mark a => a.steps+1

def test [DecidableEq X] : Result X → Adj X
  | .leaf => fun _ _ => false
  | .join a b y z => fun u v =>
    a.test u v || b.test u v ||
      decide (((u = y ∧ v = z) ∨ (u = z ∧ v = y)) ∧ u ≠ v)
  | .mark a => a.test

noncomputable def graph : Result X → SimpleGraph X
  | .leaf => ⊥
  | .join a b y z => glue a.graph b.graph y z
  | .mark a => a.graph

theorem correct [DecidableEq X] (q : Result X) : Represents q.test q.graph := by
  induction q with
  | leaf => intro u v; simp [test,graph]
  | mark a ih => exact ih
  | join a b y z ha hb =>
    intro u v
    simp only [test,Bool.or_eq_true,decide_eq_true_eq,ha u v,hb u v,graph,glue,
      sup_adj,edge_adj]

end Result

def first (p : X → Bool) (x : X) : List X → X
  | [] => x
  | y::l => if p y then y else first p x l

theorem first_ok {p : X → Bool} {v : List X} {x : X}
    (h : ∃ y ∈ v, p y = true) : p (first p x v) = true := by
  induction v with
  | nil => simp at h
  | cons y l ih =>
    rw [first]
    split
    · assumption
    next hy =>
      obtain ⟨z,hz,hp⟩ := h
      exact ih ⟨z,(List.mem_cons.mp hz).resolve_left (fun e => hy (e ▸ hp)),hp⟩

theorem first_decide {p : X → Prop} [DecidablePred p] {v : List X}
    (hv : ∀ i, i ∈ v) (x : X) (h : ∃ y, p y) :
    p (first (fun a => decide (p a)) x v) := by
  obtain ⟨y,hy⟩ := h
  exact of_decide_eq_true (first_ok (p := fun a => decide (p a)) ⟨y,hv y,decide_eq_true hy⟩)

#print axioms Result.correct
#print axioms first_decide
end KiwiLean.R412.Stretch.Cone.Run
