import KiwiLean.R412.PinSelection
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# R412 §8: actual local ancestors of a spanning tree

On a rooted spanning tree an ancestor belongs to the induced forest
exactly when the prefix up to that vertex stays in the source ball.
The first exit leaves a last vertex at the exact integer boundary radius.
For members in the inner half, every such path pays the trip back to
the anchor. This supplies all local forest hypotheses.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Markers SimpleGraph

variable {X : Type*} {G T : SimpleGraph X} {a x y : X} {R : ℕ}

def ancestor (G T : SimpleGraph X) (a : X) (R : ℕ) (x y : X) : Prop :=
  ∃ q : T.Walk x y, ∃ t : T.Walk y a,
    (q.append t).IsPath ∧ ∀ z ∈ q.support, G.dist a z ≤ R

theorem ancestor_of_prefix [DecidableEq X] (q : T.Walk x y) (t : T.Walk y a)
    (hp : (q.append t).IsPath) (hq : ∀ z ∈ q.support, G.dist a z ≤ R) :
    ∀ z ∈ q.support, ancestor G T a R x z := by
  intro z hz
  refine ⟨q.takeUntil z hz,(q.dropUntil z hz).append t,?_,
    fun u hu => hq u ((q.support_takeUntil_prefix_support hz).subset hu)⟩
  rwa [Walk.append_assoc,q.take_spec hz]

theorem prefix_to_radius (hG : G.Connected) (hT : T ≤ G)
    (p : T.Walk x a) (hx : G.dist a x ≤ R) :
    ∃ r, ∃ q : T.Walk x r, ∃ t : T.Walk r a, q.append t = p ∧
      (∀ z ∈ q.support, G.dist a z ≤ R) ∧ (r = a ∨ G.dist a r = R) := by
  induction p with
  | @nil x => exact ⟨x,.nil,.nil,rfl,by simp,.inl rfl⟩
  | @cons u v z huv p ih =>
    by_cases h : G.dist z v ≤ R
    · obtain ⟨r,q,t,hq,hw,hr⟩ := ih h
      refine ⟨r,.cons huv q,t,by rw [Walk.cons_append,hq],?_,hr⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb'
      · exact hx
      exact hw b hb'
    have hh := hG.dist_triangle (u := z) (v := u) (w := v)
    rw [dist_eq_one_iff_adj.mpr (hT huv)] at hh
    exact ⟨u,.nil,.cons huv p,by rw [Walk.nil_append],by simpa,.inr (by omega)⟩

variable [Fintype X] {S : Finset X}

def used (G T : SimpleGraph X) (a : X) (R : ℕ) (S : Finset X) : Finset X :=
  univ.filter fun y => ∃ x ∈ S, ancestor G T a R x y

theorem mem_used : y ∈ used G T a R S ↔ ∃ x ∈ S, ancestor G T a R x y := by
  simp [used]

theorem used_radius (h : y ∈ used G T a R S) : G.dist a y ≤ R := by
  obtain ⟨_,_,p,_,_,hp⟩ := mem_used.mp h
  exact hp _ p.end_mem_support

theorem used_forest [DecidableEq X] (hG : G.Connected) (hT : T.IsTree) (hle : T ≤ G)
    (hS : ∀ x ∈ S, 2 * G.dist a x ≤ R) :
    Nonempty (Forest G a (used G T a R S) S) := by
  apply forest_of_paths
  · intro x hx
    obtain ⟨p,hp,_⟩ := hT.existsUnique_path x a
    refine mem_used.mpr ⟨x,hx,.nil,p,by simpa,?_⟩
    simpa using (show G.dist a x ≤ R by have := hS x hx; omega)
  · intro u hu
    obtain ⟨x,hx,p,t,hp,hq⟩ := mem_used.mp hu
    refine ⟨x,hx,p.mapLe hle,?_⟩
    rw [Walk.support_mapLe_eq_support]
    exact fun z hz => mem_used.mpr ⟨x,hx,ancestor_of_prefix p t hp hq z hz⟩
  intro x hx
  obtain ⟨p,hp,_⟩ := hT.existsUnique_path x a
  obtain ⟨r,q,t,he,hq,hr⟩ := prefix_to_radius hG hle p
    (show G.dist a x ≤ R by have := hS x hx; omega)
  have hh : (q.append t).IsPath := he.symm ▸ hp
  have hw : ∀ z ∈ (q.mapLe hle).support, z ∈ used G T a R S := by
    rw [Walk.support_mapLe_eq_support]
    exact fun z hz => mem_used.mpr ⟨x,hx,ancestor_of_prefix q t hh hq z hz⟩
  rcases hr with rfl|hr
  · exact .inl ⟨_,hw⟩
  refine .inr ⟨r,q.mapLe hle,hh.of_append_left.mapLe hle,hw,?_⟩
  unfold gd
  exact_mod_cast (show 2*G.dist a x ≤ G.dist a r by rw [hr]; exact hS x hx)

end KiwiLean.R412.Routing
