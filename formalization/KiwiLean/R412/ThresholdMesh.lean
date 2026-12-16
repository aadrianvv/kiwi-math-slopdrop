import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# R412, POLYLOG §3: threshold meshes

Finite endpoint arithmetic over any ordered field, including the
rationals. The elementary interval ending at each mesh point starts
at its predecessor. Its primitive at an arbitrary argument is a
difference of two minima, so the full primitive telescopes.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Threshold

variable {α : Type*} [LinearOrder α]

def last (S : Finset α) (a : α) := (insert a S).max' (insert_nonempty _ _)
def prev (S : Finset α) (a t : α) := last (S.filter (· < t)) a

variable {S : Finset α} {a b t x y : α}

theorem last_eq (ha : a ≤ b) (hb : b ∈ S) (hu : ∀ u ∈ S, u ≤ b) : last S a = b := by
  apply (max'_eq_iff _ _ _).mpr
  exact ⟨mem_insert_of_mem hb,fun u h => by rcases mem_insert.mp h with rfl|h; exact ha; exact hu u h⟩

theorem le_prev (a t : α) (S : Finset α) : a ≤ prev S a t :=
  le_max' _ _ (mem_insert_self ..)

theorem prev_le (S : Finset α) (h : a ≤ t) : prev S a t ≤ t := by
  apply max'_le _ (insert_nonempty _ _)
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact h
  · exact (mem_filter.mp hu).2.le

theorem lower_prev (a : α) (hx : x ∈ S) (h : x < t) : x ≤ prev S a t :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩))

variable [Field α] [IsStrictOrderedRing α]

theorem telescope (S : Finset α) (a : α) (h : ∀ t ∈ S, a ≤ t) (f : α → α) :
    ∑ t ∈ S, (f t - f (prev S a t)) = f (last S a) - f a := by
  induction S using Finset.induction_on_max with
  | empty => simp [last]
  | insert t S ht ih =>
    have hat := h t (mem_insert_self ..)
    have hS : ∀ x ∈ S, a ≤ x := fun x hx => h _ (mem_insert_of_mem hx)
    have hn : t ∉ S := fun h => (ht _ h).false
    have hu : ∀ z ∈ insert t S, z ≤ t := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact le_rfl
      · exact (ht z hz).le
    have he : prev (insert t S) a t = last S a := by
      simp only [prev,filter_insert,lt_self_iff_false,ite_false]
      rw [filter_true_of_mem ht]
    have hm : ∀ x ∈ S, prev (insert t S) a x = prev S a x := by
      intro x hx
      simp [prev,filter_insert,(ht _ hx).not_gt]
    rw [sum_insert hn,he,last_eq hat (mem_insert_self ..) hu]
    rw [sum_congr rfl (fun x hx => congrArg (fun z => f x - f z) (hm x hx)),ih hS]
    linarith

def slice (a b x : α) := min x b - min x a

theorem slice_nonneg (hab : a ≤ b) (x : α) : 0 ≤ slice a b x :=
  sub_nonneg.mpr (min_le_min le_rfl hab)

theorem slice_mono (hab : a ≤ b) : Monotone (slice a b) := by
  intro x y hxy
  by_cases hx : x ≤ a
  · rw [show slice a b x = 0 by simp [slice,min_eq_left hx,min_eq_left (hx.trans hab)]]
    exact slice_nonneg hab y
  · have ha := le_of_not_ge hx
    simp only [slice,min_eq_right ha,min_eq_right (ha.trans hxy)]
    exact sub_le_sub_right (min_le_min hxy le_rfl) _

theorem slice_change (a b : α) (hxy : x ≤ y) : slice a b y - slice a b x ≤ y - x := by
  have ha : min x a ≤ min y a := min_le_min hxy le_rfl
  have hb : min y b - min x b ≤ y-x := by
    rcases le_total x b with h|h
    · rw [min_eq_left h]; exact sub_le_sub_right (min_le_left _ _) _
    · rw [min_eq_right h,min_eq_right (h.trans hxy)]; exact (sub_self _).le.trans (sub_nonneg.mpr hxy)
  unfold slice
  linarith

theorem slices_sum (ha : ∀ t ∈ S, a ≤ t) (hb : b ∈ S) (hu : ∀ t ∈ S, t ≤ b) (x : α) :
    ∑ t ∈ S, slice (prev S a t) t x = slice a b x := by
  unfold slice
  exact (telescope S a ha (fun t => min x t)).trans (by rw [last_eq (ha b hb) hb hu])

end KiwiLean.R412.Threshold
