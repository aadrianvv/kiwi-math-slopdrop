import KiwiLean.R412.TrialLayout

/-!
# R412: disjoint interior vertex lists for the real courses

Strip the two fixed endpoints of each internal course and the
initial endpoint of each terminal course. A terminal endpoint
will be created as a fresh vertex, since the auxiliary vertex
that represents it need not be last in the chosen course.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}

structure Interiors (P : ∀ e, N.Road e) (Z : E → Course X) where
  inner : E → List X
  lines : ∀ e, (Z e).order = (R.ruler e).left ::
    (inner e ++ (if (P e).internal then [(R.ruler e).right] else []))
  simple : ∀ e, (inner e).Nodup
  fresh : ∀ e x, x ∈ inner e → ∀ f, ¬N.onPort f x
  separate : ∀ e f x, x ∈ inner e → x ∈ inner f → e = f
  covers : ∀ x, (∃ f, N.onPort f x) ∨ ∃ e, x ∈ inner e

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {D : C.Choice T H W σ}

variable (h : Skeleton D P Z)

include h

theorem Skeleton.middle (e : E) :
    ∃ ys, (Z e).order = (R.ruler e).left ::
      (ys ++ (if (P e).internal then [(R.ruler e).right] else [])) := by
  obtain ⟨t,ht⟩ := h.start e
  by_cases hi : (P e).internal = true
  · obtain ⟨s,hs⟩ := h.finish e hi
    cases s with
    | nil =>
      have he := (List.cons.inj (ht.symm.trans hs)).1
      exact ((P e).bridge hi).2 he |>.elim
    | cons x s =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (ht.symm.trans hs)
      exact ⟨s,by rw [ite_eq_left hi]; exact ht⟩
  exact ⟨t,by rw [ite_eq_right hi,List.append_nil]; exact ht⟩

theorem Skeleton.interiors : Nonempty (Interiors P Z) := by
  choose t ht using h.middle
  have hm (e : E) (x : X) (hx : x ∈ t e) : x ∈ (Z e).order := by
    rw [ht]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have he (e : E) (x : X) (hx : x ∈ t e) : ¬N.onPort e x := by
    have hu := h.distinct e
    rw [ht,List.nodup_cons] at hu
    intro hp
    rcases (P e).ports x hp with rfl|⟨hi,rfl⟩
    · exact hu.1 (List.mem_append_left _ hx)
    exact (List.nodup_append'.mp hu.2).2.2 hx (by simp [hi])
  refine ⟨⟨t,ht,?_,?_,?_,?_⟩⟩
  · intro e
    have hu := h.distinct e
    rw [ht,List.nodup_cons] at hu
    exact (List.nodup_append'.mp hu.2).1
  · intro e x hx f hf
    by_cases hne : e = f
    · exact he e x hx (hne ▸ hf)
    exact he e x hx (h.meet e f hne x (hm e x hx) ((h.mem _ _).mpr (N.port D hf).1)).1
  · intro e f x hx hy
    by_contra hn
    exact he e x hx (h.meet e f hn x (hm _ _ hx) (hm _ _ hy)).1
  intro x
  obtain ⟨e,he⟩ := h.covers x
  rw [ht,List.mem_cons,List.mem_append] at he
  rcases he with rfl|he|he
  · exact .inl ⟨e,(P e).start⟩
  · exact .inr ⟨e,he⟩
  split at he
  · next hi =>
    obtain rfl := List.mem_singleton.mp he
    exact .inl ⟨e,((P e).bridge hi).1.2.1⟩
  contradiction

end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
