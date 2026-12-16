import KiwiLean.R412.ConeOracle

/-!
# R412: the actual sequence of price updates

The preceding demand vector is materialized in a finite table. A
recursive call produces both this table and the trees already built;
each new round calls the demand solver exactly once, then stores
the full next vector. No evaluation of a past vector recursively
recomputes the preceding oracle calls.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

structure Log (X J : Type*) where
  out : List (Result X)
  entries : Finset (J × ℕ)

def store (w : J → ℕ) := univ.image fun j => (j,w j)

def read (A : Finset (J × ℕ)) (j : J) := ∑ p ∈ A, if p.1 = j then p.2 else 0

omit [Fintype X] [DecidableEq X] in
lemma read_store (w : J → ℕ) : read (store w) = w := by
  funext j
  rw [read,store,sum_image]
  · simp
  exact fun _ _ _ _ h => (Prod.mk.inj h).1

variable (g : Adj X) (v : List X) (src dst : J → X) (o : X)

def rounds : ℕ → Log X J
  | 0 => ⟨[],store (fun _ => 1)⟩
  | t+1 =>
    let L := rounds t
    let w := read L.entries
    let a := picker g v src dst o w
    let w' := fun j => w j * (Fintype.card X + rank a.test (dst j) (src j))
    ⟨L.out ++ [a],store w'⟩

variable {G : SimpleGraph X} (E : Edges G J)

noncomputable def demand (t : ℕ) :=
  weight (costs E (fun w => (picker g v E.src E.dst o w).graph)) (Fintype.card X) t

noncomputable def resultAt (t : ℕ) :=
  picker g v E.src E.dst o (demand g v o E t)

theorem rounds_spec (t : ℕ) :
    let L := rounds g v E.src E.dst o t
    L.entries = store (demand g v o E t) ∧
    L.out = (List.range t).map (resultAt g v o E) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨hw,hl⟩ := ih
    simp only [rounds,hw,read_store,hl,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    refine ⟨congrArg store (funext fun j => ?_),rfl⟩
    rw [(Result.correct _).dist_eq]
    exact (congrFun (show demand g v o E (t+1) = fun j =>
      demand g v o E t j * (Fintype.card X +
        (resultAt g v o E t).graph.dist (E.src j) (E.dst j)) by
      funext i
      unfold demand
      rw [weight]
      rfl) j).symm

def extract (L : Log X J) (t : ℕ) := L.out[t]?.getD .leaf

theorem extract_eq {t i : ℕ} (hi : i < t) :
    extract (rounds g v E.src E.dst o t) i = resultAt g v o E i := by
  rw [extract,(rounds_spec g v o E t).2,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi),List.getElem_range]
  rfl

#print axioms rounds_spec
#print axioms extract_eq
end KiwiLean.R412.Stretch.Cone.Run
