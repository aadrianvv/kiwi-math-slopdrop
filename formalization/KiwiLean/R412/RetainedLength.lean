import KiwiLean.R412.ThresholdMesh

/-!
# R412: the retained cumulative coordinate

Delete the elementary intervals on which the load exceeds the
threshold. The deleted-length estimate controls the loss on every
subinterval at once, not only the full range.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Threshold

variable {α : Type*} [LinearOrder α]

structure Mesh (S : Finset α) (a b : α) : Prop where
  lower : ∀ t ∈ S, a ≤ t
  top : b ∈ S
  upper : ∀ t ∈ S, t ≤ b

variable [Field α] [IsStrictOrderedRing α]

def cell (S : Finset α) (a B : α) (load : α → α) (t x : α) :=
  if load t ≤ B then slice (prev S a t) t x else 0

def retained (S : Finset α) (a B : α) (load : α → α) (x : α) :=
  ∑ t ∈ S, cell S a B load t x

variable {S : Finset α} {a b t x y B : α} {load : α → α}

theorem slice_width (a b x : α) (h : a ≤ b) : slice a b x ≤ b-a := by
  by_cases hx : x ≤ a
  · simp [slice,min_eq_left hx,min_eq_left (hx.trans h),h]
  · unfold slice
    rw [min_eq_right (le_of_not_ge hx)]
    exact sub_le_sub_right (min_le_right _ _) _

theorem cell_mono (h : a ≤ t) : Monotone (cell S a B load t) := by
  intro x y hxy
  unfold cell
  split
  · exact slice_mono (prev_le _ h) hxy
  · exact le_rfl

namespace Mesh

variable (h : Mesh S a b)

include h

theorem increasing : Monotone (retained S a B load) :=
  fun _ _ hxy => sum_le_sum fun t ht => cell_mono (h.lower t ht) hxy

omit [IsStrictOrderedRing α] in
theorem below (hx : x ≤ a) : retained S a B load x = 0 := by
  unfold retained
  refine sum_eq_zero fun t ht => ?_
  simp [cell,slice,min_eq_left (hx.trans (h.lower _ ht)),min_eq_left (hx.trans (le_prev a t S))]

omit [IsStrictOrderedRing α] in
theorem above (hx : b ≤ x) : retained S a B load x = retained S a B load b := by
  refine sum_congr rfl fun t ht => ?_
  have ht' := h.upper t ht
  have hp := (prev_le S (h.lower t ht)).trans ht'
  simp [cell,slice,min_eq_right ht',min_eq_right hp,min_eq_right (ht'.trans hx),
    min_eq_right (hp.trans hx)]

theorem change (hxy : x ≤ y) :
    retained S a B load y - retained S a B load x ≤ slice a b y - slice a b x := by
  rw [← slices_sum h.lower h.top h.upper,← slices_sum h.lower h.top h.upper]
  unfold retained
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  unfold cell
  split
  · exact le_rfl
  · rw [sub_self]
    exact sub_nonneg.mpr (slice_mono (prev_le S (h.lower t ht)) hxy)

theorem lipschitz (x y : α) :
    |retained S a B load x - retained S a B load y| ≤ |x-y| := by
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (h.increasing hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h.change hxy).trans (slice_change _ _ hxy)
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.increasing hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (h.change hyx).trans (slice_change _ _ hyx)

theorem range (x : α) : 0 ≤ retained S a B load x ∧ retained S a B load x ≤ b-a := by
  have h1 : retained S a B load a = 0 := h.below le_rfl
  have h2 := h.lower b h.top
  have h3 := h.change (B := B) (load := load) h2
  simp only [slice,min_eq_right h2,min_self,min_eq_left h2,h1,sub_zero,sub_self] at h3
  constructor
  · rcases le_total x a with hx|hx
    · exact (h.below hx).ge
    · exact h1.ge.trans (h.increasing hx)
  · rcases le_total x b with hx|hx
    · exact (h.increasing hx).trans h3
    · exact (h.above hx).le.trans h3

theorem loss (hB : 0 ≤ B) (hl : ∀ t ∈ S, 0 ≤ load t) (x y : α) :
    B * ((slice a b y - slice a b x) - (retained S a B load y - retained S a B load x)) ≤
      ∑ t ∈ S, load t * (t - prev S a t) := by
  rw [← slices_sum h.lower h.top h.upper,← slices_sum h.lower h.top h.upper]
  unfold retained
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hh := prev_le S (h.lower t ht)
  unfold cell
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (hl t ht) (sub_nonneg.mpr hh)
  · rename_i hgt
    rw [sub_self,sub_zero]
    have he := slice_width _ _ y hh
    have hz := slice_nonneg hh x
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ hz).trans he) hB).trans
      (mul_le_mul_of_nonneg_right (le_of_not_ge hgt) (sub_nonneg.mpr hh))

end Mesh

end KiwiLean.R412.Threshold
