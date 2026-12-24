import KiwiLean.R412.LocalLinks

/-!
# R412: the short components and their incident long edges

No two distinct incident edges of the same center share an
external end. Fold every such external end onto its unique
attachment. This is a retraction of each star onto its short
tree. Neither a simple original graph nor a global tree
hypothesis is needed.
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

structure Sectors (H : Diagram V E) (S : Finset E) (C : Type*) where
  tag : V → C
  fibre : ∀ u v, tag u = tag v ↔ H.Linked S u v
  forest : H.Forest S
  outside : ∀ e ∉ S, tag (H.src e) ≠ tag (H.dst e)
  unique : ∀ e ∉ S, ∀ f ∉ S,
    ((tag (H.src e) = tag (H.src f) ∧ tag (H.dst e) = tag (H.dst f)) ∨
     (tag (H.src e) = tag (H.dst f) ∧ tag (H.dst e) = tag (H.src f))) → e = f

namespace Sectors

variable (P : H.Sectors S C) {c : C}

def atNode (c : C) (e : E) := P.tag (H.src e) = c ∨ P.tag (H.dst e) = c

theorem short (he : e ∈ S) : P.tag (H.src e) = P.tag (H.dst e) :=
  (P.fibre _ _).mpr (.edge he)

theorem short_ends (h : P.atNode c e) (he : e ∈ S) :
    P.tag (H.src e) = c ∧ P.tag (H.dst e) = c := by
  rcases h with hu|hv
  · exact ⟨hu,(P.short he).symm.trans hu⟩
  exact ⟨(P.short he).trans hv,hv⟩

theorem far_name {d : C} (hne : c ≠ d) (he : P.atNode c e) (he' : P.atNode d e)
    (hf : P.atNode c f) (hf' : P.atNode d f) : e = f := by
  have pair {j : E} (hu : P.atNode c j) (hv : P.atNode d j) :
      j ∉ S ∧ ((P.tag (H.src j) = c ∧ P.tag (H.dst j) = d) ∨
        (P.tag (H.src j) = d ∧ P.tag (H.dst j) = c)) := by
    refine ⟨fun hj => hne ((P.short_ends hu hj).1.symm.trans (P.short_ends hv hj).1),?_⟩
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact (hne (hu.symm.trans hv)).elim
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hv,hu⟩
    exact (hne (hu.symm.trans hv)).elim
  obtain ⟨h₁,h₂⟩ := pair he he'
  obtain ⟨h₃,h₄⟩ := pair hf hf'
  refine P.unique _ h₁ _ h₃ ?_
  rcases h₂ with ⟨a,b⟩|⟨a,b⟩ <;> rcases h₄ with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨a.trans x.symm,b.trans y.symm⟩
  · exact .inr ⟨a.trans y.symm,b.trans x.symm⟩
  · exact .inr ⟨a.trans y.symm,b.trans x.symm⟩
  exact .inl ⟨a.trans x.symm,b.trans y.symm⟩

def nearEnd (c : C) (e : E) := if P.tag (H.src e) = c then H.src e else H.dst e

def collapse (c : C) (v : V) :=
  if P.tag v = c then v else
  if h : ∃ f, P.atNode c f ∧ P.atNode (P.tag v) f then P.nearEnd c h.choose else v

theorem collapse_here (h : P.tag v = c) : P.collapse c v = v := by
  rw [collapse,ite_eq_left h]

theorem collapse_there (h : P.tag v ≠ c) (he : P.atNode c e) (hv : P.atNode (P.tag v) e) :
    P.collapse c v = P.nearEnd c e := by
  have hh : ∃ f, P.atNode c f ∧ P.atNode (P.tag v) f := ⟨e,he,hv⟩
  rw [collapse,ite_eq_right h,dite_eq_left hh,
    P.far_name h.symm hh.choose_spec.1 hh.choose_spec.2 he hv]

theorem collapse_long (h : P.atNode c e) (he : e ∉ S) :
    P.collapse c (H.src e) = P.collapse c (H.dst e) := by
  rcases h with h|h
  · have hh := P.outside e he
    rw [P.collapse_here h,P.collapse_there (show P.tag (H.dst e) ≠ c from
      fun ht => hh (h.trans ht.symm)) (.inl h) (.inr rfl),nearEnd,ite_eq_left h]
  have hh : P.tag (H.src e) ≠ c := fun ht => P.outside e he (ht.trans h.symm)
  rw [P.collapse_here h,P.collapse_there hh (.inr h) (.inl rfl),nearEnd,ite_eq_right hh]

end Sectors
end Diagram
end KiwiLean.R412.Routing
