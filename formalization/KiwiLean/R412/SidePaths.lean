import KiwiLean.R412.Projection

/-!
# R412 §6: extending a competing edge to a leaf

In a split tree, a path from an endpoint going away from the test edge
uses only edges on the corresponding side. Conversely every such edge
extends to a leaf path on that side. The latter uses only nonemptiness
of the leaf set on each side of every cut.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E J : Type*} (T : SplitTree V E)

def endAt (e : E) (b : Bool) := if b then T.v e else T.u e

def inSide (e : E) (b : Bool) (f : E) : Prop :=
  T.side e (T.u f) = b ∧ T.side e (T.v f) = b

def spans (leaf : J → V) : Prop := ∀ f c, ∃ i, T.side f (leaf i) = c

theorem side_endAt (e : E) (b : Bool) : T.side e (T.endAt e b) = b := by
  cases b <;> simp [endAt,T.start,T.finish]

theorem side_other_end {e f : E} (h : f ≠ e) (b c : Bool) :
    T.side f (T.endAt e b) = T.side f (T.endAt e c) := by
  cases b <;> cases c <;> simp [endAt,T.other e f h]

variable {e f : E} {b : Bool} {leaf : J → V}

theorem inSide_of_ne {y : V} (hy : T.side e y = b)
    (h : T.side f (T.endAt e b) ≠ T.side f y) : T.inSide e b f := by
  have hfe : f ≠ e := by
    rintro rfl
    exact h ((T.side_endAt _ _).trans hy.symm)
  obtain ⟨i,j,hc⟩ := T.compatible e f
  have hfj := hc _ (T.side_endAt e i)
  rw [T.side_other_end hfe i b] at hfj
  have hi : i ≠ b := by
    rintro rfl
    have hh := hc y hy
    revert h hfj hh
    cases T.side f (T.endAt e i) <;> cases T.side f y <;> cases j <;> simp
  have h₁ : T.side e (T.u f) = b := by
    have hn : T.side e (T.u f) ≠ i := by
      intro hx
      have hh := hc (T.endAt f j) (by
        rw [T.side_other_end (Ne.symm hfe) j false]
        exact hx)
      exact hh (T.side_endAt _ _)
    revert hn hi
    cases T.side e (T.u f) <;> cases b <;> cases i <;> simp
  exact ⟨h₁,(T.other f e (Ne.symm hfe)).symm.trans h₁⟩

theorem extend_to_leaf (hl : T.spans leaf) (hf : T.inSide e b f) :
    ∃ i, T.side e (leaf i) = b ∧ T.side f (T.endAt e b) ≠ T.side f (leaf i) := by
  have hfe : f ≠ e := by
    rintro rfl
    have hh := hf.1.trans hf.2.symm
    rw [T.start,T.finish] at hh
    contradiction
  obtain ⟨i,hi⟩ := hl f (!(T.side f (T.endAt e b)))
  have hn : T.side f (T.endAt e b) ≠ T.side f (leaf i) := by
    rw [hi]
    cases T.side f (T.endAt e b) <;> simp
  refine ⟨i,?_,hn⟩
  by_contra he
  have he' : T.side e (T.endAt f (T.side f (leaf i))) ≠ T.side e (leaf i) := by
    rw [T.side_other_end (Ne.symm hfe) _ false]
    change T.side e (T.u f) ≠ _
    rw [hf.1]
    exact Ne.symm he
  have ht := T.inSide_of_ne rfl he'
  have hu : T.side f (T.endAt e b) = T.side f (leaf i) := by
    rw [T.side_other_end hfe b false]
    exact ht.1
  exact hn hu

end KiwiLean.R412.SplitTree
