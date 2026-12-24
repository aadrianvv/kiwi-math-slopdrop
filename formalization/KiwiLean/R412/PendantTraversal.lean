import KiwiLean.R412.TripCompression
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# R412: actual traversal of a terminal extension

Project every vertex off the pendant edge to its sole junction.
This scalar coordinate is nonexpanding along every temporary trip.
Connectedness now gives the traversal from the least to the greatest
occupied position, even beyond the nominal length of a terminal ray.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Temporary

variable {X E : Type*} (Y : Temporary X E) (e : E)

def Pendant : Prop :=
  ∀ x f, e ≠ f → Y.onEdge e x → Y.onEdge f x → Y.pos e x = 0

def ray (x : X) := if Y.onEdge e x then Y.pos e x else 0

variable {Y e} {x y : X} {r U : ℝ} (h : Y.Pendant e)

include h

theorem Pendant.off {f : E} (hne : e ≠ f) (hf : Y.onEdge f x) : Y.ray e x = 0 := by
  unfold ray
  split
  · next hx => exact h x f hne hx hf
  · exact rfl

theorem Pendant.distance (p : Y.Trip x y r) : |Y.ray e x-Y.ray e y| ≤ r := by
  induction p with
  | stay => simp
  | @segment x y z c f hx hy _ ih =>
    refine (abs_sub_le _ (Y.ray e y) _).trans (add_le_add ?_ ih)
    by_cases he : e = f
    · subst f
      simp only [ray,ite_eq_left hx,ite_eq_left hy,le_refl]
    rw [h.off he hx,h.off he hy,sub_self,abs_zero]
    exact abs_nonneg _

theorem Pendant.traversal {G : SimpleGraph X} (hg : G.Connected)
    (hj : ∀ a b, G.Adj a b → ∃ r, Y.Trip a b r ∧ r ≤ U)
    (C : Course X) (hm : ∀ u, u ∈ C.order ↔ Y.onEdge e u)
    (hp : ∀ u ∈ C.order, C.pos u = Y.pos e u)
    (hn : ∀ u ∈ C.order, 0 ≤ C.pos u) : Nonempty (C.Traversal U) := by
  by_cases hs : C.order.toFinset.Nonempty
  · obtain ⟨x,hx,hl⟩ := exists_min_image _ C.pos hs
    obtain ⟨y,hy,hu⟩ := exists_max_image _ C.pos hs
    have hr (u : X) (h : u ∈ C.order) : Y.ray e u = C.pos u := by
      rw [ray,ite_eq_left ((hm _).mp h),hp u h]
    obtain ⟨w⟩ := hg x y
    have he := hr x (List.mem_toFinset.mp hx)
    have hf := hr y (List.mem_toFinset.mp hy)
    refine ⟨⟨fun i => Y.ray e (w.getVert i),w.length,?_,?_,?_,?_⟩⟩
    · intro u hm
      rw [w.getVert_zero,he]
      exact hl u (List.mem_toFinset.mpr hm)
    · intro u hm
      rw [w.getVert_length,hf]
      exact hu u (List.mem_toFinset.mpr hm)
    · intro i hi
      obtain ⟨_,h₁,h₂⟩ := hj _ _ (w.adj_getVert_succ hi)
      linarith [(abs_le.mp ((h.distance h₁).trans h₂)).1]
    intro i _ _ hi _
    rw [w.getVert_zero,he] at hi
    have hm' : w.getVert i ∈ C.order := by
      apply (hm _).mpr
      by_contra ht
      rw [ray,ite_eq_right ht] at hi
      exact hi.not_ge (hn x (List.mem_toFinset.mp hx))
    exact ⟨_,hm',(hr _ hm').symm⟩
  have hh (u : X) (hu : u ∈ C.order) : False := hs ⟨u,List.mem_toFinset.mpr hu⟩
  exact ⟨⟨fun _ => 0,0,fun _ hu => (hh _ hu).elim,fun _ hu => (hh _ hu).elim,
    fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ _ hi _ _ => (Nat.not_lt_zero _ hi).elim⟩⟩

end KiwiLean.R412.Routing.Temporary
