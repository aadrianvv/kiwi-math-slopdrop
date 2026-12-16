import KiwiLean.R412.SplitTree

/-!
# R412: the tree projection multiset identity

For every potential on host positions, the sum of its values on
all projections minus its value at the original position is
constant. Across an edge, every other cut stays fixed. The same
replacement works at an interior point, so arbitrary points do
not require a subdivision of the tree or a choice of walk.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E Y : Type*} (T : SplitTree V E) (p : V → Y)

def foot (e : E) (x : V) := if T.side e x then T.v e else T.u e

def Projected (y : Y) (q : E → Y) :=
  (∃ x : V, p x = y ∧ ∀ e, q e = p (T.foot e x)) ∨
    ∃ e : E, q e = y ∧ ∀ f, f ≠ e → q f = p (T.foot f (T.u e))

variable [Fintype E] (φ : Y → ℝ)

def offset (x : V) := (∑ e, φ (p (T.foot e x))) - φ (p x)

theorem change_one {e : E} (q : E → Y) (y : Y) (he : q e = y)
    (h : ∀ f, f ≠ e → q f = p (T.foot f (T.u e))) :
    (∑ f, φ (q f)) - φ y = T.offset p φ (T.u e) := by
  have hh : ∑ f, (φ (q f) - φ (p (T.foot f (T.u e)))) = φ y - φ (p (T.u e)) := by
    rw [sum_eq_single e]
    · simp [he,foot,T.start]
    · intro f _ hf
      rw [h f hf,sub_self]
    · simp
  rw [sum_sub_distrib] at hh
  unfold offset
  linarith

theorem edge_offset (e : E) : T.offset p φ (T.v e) = T.offset p φ (T.u e) := by
  refine T.change_one p φ (fun f => p (T.foot f (T.v e))) _ ?_ ?_
  · simp [foot,T.finish]
  · intro f hf
    simp only [foot,T.other e f hf]

theorem constant_offset (a b : V) : T.offset p φ a = T.offset p φ b := by
  by_contra h
  obtain ⟨e,he⟩ := T.connected (fun v => T.offset p φ a = T.offset p φ v) a b rfl h
  exact he (by rw [T.edge_offset])

variable {T p} {a b : Y} {q r : E → Y}

theorem Projected.offset_eq (h : T.Projected p a q) :
    ∃ z, (∑ e, φ (q e)) - φ a = T.offset p φ z := by
  rcases h with ⟨x,rfl,hx⟩|⟨e,he,hu⟩
  · exact ⟨x,by simp only [offset,hx]⟩
  · exact ⟨_,T.change_one p φ _ _ he hu⟩

theorem Projected.difference (h : T.Projected p a q) (h' : T.Projected p b r) :
    (∑ e, φ (r e)) - (∑ e, φ (q e)) = φ b - φ a := by
  obtain ⟨u,hu⟩ := h.offset_eq φ
  obtain ⟨v,hv⟩ := h'.offset_eq φ
  linarith [T.constant_offset p φ u v]

end KiwiLean.R412.SplitTree
