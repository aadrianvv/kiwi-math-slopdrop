import KiwiLean.R412.ProbeSearch
import KiwiLean.R412.StarCharts

/-!
# R412: the shortest-path pseudometric in (L5)

Use the actual Bellman output throughout. A reverse edge need not
have the same variable index, only the same rational value. Each
available variable dominates the computed pseudometric.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {V : Type*} {m : ℕ}

theorem LabelWalk.concat {links : V → V → List (Fin m)} {S : Finset V}
    {x y z : V} {p q : List (Fin m)} (hp : LabelWalk links S x y p)
    (hq : LabelWalk links S y z q) : LabelWalk links S x z (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons hu hi _ ih => exact .cons hu hi (ih hq)

structure Network (V : Type*) (m : ℕ) where
  links : V → V → List (Fin m)
  direct : V → V → Fin m
  vertices : List V
  y : Point m
  hd : ∀ a b, direct a b ∈ links a b
  hv : ∀ a, a ∈ vertices
  nn : ∀ a b i, i ∈ links a b → 0 ≤ y i
  rev : ∀ a b i, i ∈ links a b → ∃ j ∈ links b a, y j = y i

namespace Network

variable [Fintype V] (G : Network V m) {u v : V} {p : List (Fin m)}

theorem reverse (h : LabelWalk G.links univ u v p) :
    ∃ q, LabelWalk G.links univ v u q ∧ cost G.y q = cost G.y p := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons u z v i p _ hi _ ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨j,hj,hj'⟩ := G.rev u z i hi
    refine ⟨q ++ [j],hq.concat (.cons (mem_univ _) hj (.nil _)),?_⟩
    simp only [cost,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,hj']
    unfold cost at he
    rw [he,add_comm]

theorem nonnegative (h : LabelWalk G.links univ u v p) : 0 ≤ cost G.y p := by
  induction h with
  | nil => exact le_rfl
  | cons _ hi _ ih => exact add_nonneg (G.nn _ _ _ hi) ih

variable [DecidableEq V]

def route := Bellman.shortest G.links G.direct G.y G.vertices

def length (u v : V) := cost G.y (G.route u v)

theorem legal (u v : V) : LabelWalk G.links univ u v (G.route u v) :=
  (Bellman.shortest_spec G.hd G.hv G.nn u v).1

theorem minimal (h : LabelWalk G.links univ u v p) : G.length u v ≤ cost G.y p :=
  (Bellman.shortest_spec G.hd G.hv G.nn u v).2.2 p h

theorem length_self (u : V) : G.length u u = 0 :=
  le_antisymm (G.minimal (.nil u)) (G.nonnegative (G.legal u u))

theorem length_comm (u v : V) : G.length u v = G.length v u := by
  have hh (x y : V) : G.length x y ≤ G.length y x := by
    obtain ⟨q,hq,he⟩ := G.reverse (G.legal y x)
    exact (G.minimal hq).trans he.le
  exact le_antisymm (hh _ _) (hh _ _)

theorem length_tri (u v w : V) : G.length u w ≤ G.length u v + G.length v w := by
  apply (G.minimal ((G.legal u v).concat (G.legal v w))).trans
  simp only [length,cost,List.map_append,List.sum_append,le_refl]

@[instance_reducible] def metric : PseudoMetricSpace V where
  dist u v := G.length u v
  dist_self u := by rw [G.length_self,Rat.cast_zero]
  dist_comm u v := by rw [G.length_comm]
  dist_triangle u v w := by exact_mod_cast G.length_tri u v w

theorem metric_le {i : Fin m} (hi : i ∈ G.links u v) : pdist G.metric u v ≤ G.y i := by
  have hh : G.length u v ≤ G.y i := by
    simpa [cost] using G.minimal (.cons (mem_univ u) hi (.nil v))
  change (G.length u v : ℝ) ≤ _
  exact_mod_cast hh

end Network

end KiwiLean.R412.Adaptive
