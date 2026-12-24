import KiwiLean.R412.RetainedLength

/-!
# R412: labels, elementary intervals and deleted load

Represent a marking by one interval per label. This handles one
signed profile directly. It also suffices for the common deletion
of a cell partition, by enclosing each label's varying bump ranges
in one interval. No convention on null boundary points is needed.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Threshold

structure Marking (I α : Type*) where
  labels : Finset I
  mass : I → α
  lo : I → α
  hi : I → α

namespace Marking

variable {I α : Type*} [LinearOrder α] (D : Marking I α) {a b t : α} {i : I}

def grid (a b : α) := insert b
  (((D.labels.image D.lo) ∪ (D.labels.image D.hi)).filter fun t => a ≤ t ∧ t ≤ b)

theorem mesh (h : a ≤ b) : Mesh (D.grid a b) a b := by
  refine ⟨?_,mem_insert_self ..,?_⟩ <;> intro t ht <;> rcases mem_insert.mp ht with rfl|ht
  · exact h
  · exact (mem_filter.mp ht).2.1
  · exact le_rfl
  · exact (mem_filter.mp ht).2.2

theorem grid_size (a b : α) : (D.grid a b).card ≤ 2*D.labels.card+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [two_mul]
  exact (card_filter_le _ _).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem endpoint_prev {z : α} (hi : i ∈ D.labels) (hz : z = D.lo i ∨ z = D.hi i)
    (ht : t ≤ b) (hzt : z < t) : z ≤ prev (D.grid a b) a t := by
  rcases le_total z a with h|h
  · exact h.trans (le_prev ..)
  apply lower_prev _ _ hzt
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨mem_union.mpr ?_,h,hzt.le.trans ht⟩
  rcases hz with rfl|rfl
  · exact Or.inl (mem_image_of_mem _ hi)
  · exact Or.inr (mem_image_of_mem _ hi)

variable [Field α] [IsStrictOrderedRing α]

def load (t : α) := ∑ i ∈ D.labels, if D.lo i < t ∧ t ≤ D.hi i then D.mass i else 0

def trim (a b B : α) := retained (D.grid a b) a B D.load

theorem load_nonnegative (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i) (t : α) : 0 ≤ D.load t :=
  sum_nonneg fun i hi => by split; exact hw i hi; exact le_rfl

omit [IsStrictOrderedRing α] in
theorem marked_width (h : a ≤ b) (ht : t ∈ D.grid a b) (hi : i ∈ D.labels)
    (hm : D.lo i < t ∧ t ≤ D.hi i) :
    slice (prev (D.grid a b) a t) t (D.hi i) -
      slice (prev (D.grid a b) a t) t (D.lo i) = t - prev (D.grid a b) a t := by
  have hp := prev_le (D.grid a b) ((D.mesh h).lower _ ht)
  have hl := D.endpoint_prev (a := a) hi (Or.inl rfl) ((D.mesh h).upper _ ht) hm.1
  simp only [slice,min_eq_right hm.2,min_eq_right (hp.trans hm.2),min_eq_left hm.1.le,
    min_eq_left hl,sub_self,sub_zero]

theorem unmarked_width (h : a ≤ b) (ht : t ∈ D.grid a b) (hi : i ∈ D.labels)
    (hm : ¬(D.lo i < t ∧ t ≤ D.hi i)) :
    slice (prev (D.grid a b) a t) t (D.hi i) ≤
      slice (prev (D.grid a b) a t) t (D.lo i) := by
  have hp := prev_le (D.grid a b) ((D.mesh h).lower _ ht)
  rcases le_or_gt t (D.lo i) with hl|hl
  · rw [show slice (prev (D.grid a b) a t) t (D.lo i) = t - prev (D.grid a b) a t by
      simp only [slice,min_eq_right hl,min_eq_right (hp.trans hl)]]
    exact slice_width _ _ _ hp
  · have hh : D.hi i < t := lt_of_not_ge (fun hh => hm ⟨hl,hh⟩)
    have he := D.endpoint_prev (a := a) hi (Or.inr rfl) ((D.mesh h).upper _ ht) hh
    simp only [slice,min_eq_left hh.le,min_eq_left he,sub_self]
    exact slice_nonneg hp _

theorem total_load (h : a ≤ b) (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i)
    (ho : ∀ i ∈ D.labels, D.lo i ≤ D.hi i) :
    ∑ t ∈ D.grid a b, D.load t * (t - prev (D.grid a b) a t) ≤
      ∑ i ∈ D.labels, D.mass i * (D.hi i - D.lo i) := by
  have H := D.mesh h
  simp only [load,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (slice_change a b (ho i hi)) (hw i hi))
  rw [← slices_sum H.lower H.top H.upper,← slices_sum H.lower H.top H.upper,
    ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun t ht => ?_
  split
  · rename_i hm
    rw [D.marked_width h ht hi hm]
  · rw [zero_mul]
    exact mul_nonneg (hw i hi) (sub_nonneg.mpr (slice_mono
      (prev_le _ (H.lower _ ht)) (ho _ hi)))

theorem deletion {B : α} (h : a ≤ b) (hB : 0 ≤ B)
    (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i) (ho : ∀ i ∈ D.labels, D.lo i ≤ D.hi i) (x y : α) :
    B * ((slice a b y - slice a b x) - (D.trim a b B y - D.trim a b B x)) ≤
      ∑ i ∈ D.labels, D.mass i * (D.hi i - D.lo i) :=
  ((D.mesh h).loss hB (fun _ _ => D.load_nonnegative hw _) x y).trans (D.total_load h hw ho)

end Marking

end KiwiLean.R412.Threshold
