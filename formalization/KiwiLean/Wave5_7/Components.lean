import KiwiLean.Wave5_7.Boundary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace KiwiLean.Wave5_7

open Relation Finset

variable {V E : Type*} (ends : E → V × V)

def touch (a b : V) (e : E) : Prop :=
  ends e = (a,b) ∨ ends e = (b,a)

def subEdge (S : Finset E) (a b : V) : Prop :=
  ∃ e ∈ S, touch ends a b e

def reaches (S : Finset E) : V → V → Prop := ReflTransGen (subEdge ends S)

def connects (S : Finset E) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, reaches ends S a b

theorem subEdge_symm (S : Finset E) : Std.Symm (subEdge ends S) := by
  constructor
  rintro a b ⟨e,he,ht⟩
  exact ⟨e,he,ht.symm⟩

theorem reaches_symm (S : Finset E) : Std.Symm (reaches ends S) := by
  let : Std.Symm (subEdge ends S) := subEdge_symm ends S
  exact ReflTransGen.stdSymm

theorem subEdge_mono {S T : Finset E} (h : S ⊆ T) : subEdge ends S ≤ subEdge ends T := by
  rintro a b ⟨e,he,ht⟩
  exact ⟨e,h he,ht⟩

theorem reaches_mono {S T : Finset E} (h : S ⊆ T) : reaches ends S ≤ reaches ends T :=
  ReflTransGen.mono (subEdge_mono ends h)

def componentSetoid (S : Finset E) : Setoid V where
  r := reaches ends S
  iseqv := ⟨fun _ => ReflTransGen.refl,fun h => (reaches_symm ends S).symm _ _ h,fun h => h.trans⟩

abbrev Components (S : Finset E) := Quotient (componentSetoid ends S)

def component (S : Finset E) (v : V) : Components ends S := ⟦v⟧

theorem component_eq_iff (S : Finset E) (a b : V) :
    component ends S a = component ends S b ↔ reaches ends S a b :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (componentSetoid ends S) _ _ h⟩

noncomputable def componentEdges (S : Finset E) (c : Components ends S) : Finset E := by
  classical
  exact S.filter (fun e => component ends S (ends e).1 = c)

theorem component_of_edge {S : Finset E} {a b : V} (h : subEdge ends S a b) :
    component ends S a = component ends S b :=
  (component_eq_iff ends S _ _).mpr (ReflTransGen.single h)

theorem subEdge_in_component {S : Finset E} {a b : V} {c : Components ends S}
    (h : subEdge ends S a b) (ha : component ends S a = c) :
    subEdge ends (componentEdges ends S c) a b := by
  classical
  obtain ⟨e,he,ht⟩ := h
  refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,ht⟩
  rcases ht with hp | hp
  · simpa [hp] using ha
  · simpa [hp] using (component_of_edge ends ⟨e,he,Or.inl hp⟩).trans ha

theorem reaches_in_component {S : Finset E} {a b : V} {c : Components ends S}
    (ha : component ends S a = c) (h : reaches ends S a b) :
    reaches ends (componentEdges ends S c) a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail x y hx hy ih =>
    have H := ((component_eq_iff ends S a x).mpr hx).symm.trans ha
    exact ih.tail (subEdge_in_component ends hy H)

noncomputable def interfaceSlice (S : Finset E) (A : Finset V) (c : Components ends S) : Finset V := by
  classical
  exact A.filter (fun v => component ends S v = c)

theorem connects_interfaceSlice (S : Finset E) (A : Finset V) (c : Components ends S) :
    connects ends (componentEdges ends S c) (interfaceSlice ends S A c) := by
  classical
  intro a ha b hb
  have H := (Finset.mem_filter.mp (show a ∈ A.filter _ from ha)).2
  have J := (Finset.mem_filter.mp (show b ∈ A.filter _ from hb)).2
  exact reaches_in_component ends H ((component_eq_iff ends S _ _).mp (H.trans J.symm))

noncomputable instance componentFintype [Fintype V] (S : Finset E) :
    Fintype (Components ends S) := by
  classical
  exact Fintype.ofSurjective (component ends S) (fun c => Quotient.inductionOn c (fun v => ⟨v,rfl⟩))


theorem componentEdges_card_sum [Fintype V] (S : Finset E) :
    ∑ c : Components ends S, (componentEdges ends S c).card = S.card := by
  classical
  unfold componentEdges
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

end KiwiLean.Wave5_7
