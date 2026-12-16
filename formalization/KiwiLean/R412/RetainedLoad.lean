import KiwiLean.R412.Marking

/-!
# R412: the local retained-level load bound

For an arbitrary subfamily and arbitrary subintervals of its marks
inside a common window, the weighted sum of retained oscillations is
at most the load threshold times the retained width of that window.
This uses the actual range, even if it is much smaller than the full
threshold interval, as required for quotient profiles.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Threshold.Marking

variable {I α : Type*} [LinearOrder α] [Field α] [IsStrictOrderedRing α]
  (D : Marking I α) {a b t x y B : α} {U : Finset I} {l r : I → α}

theorem cell_load (h : a ≤ b) (ht : t ∈ D.grid a b)
    (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i) (hU : U ⊆ D.labels)
    (hxy : x ≤ y) (hl : ∀ i ∈ U, x ≤ l i ∧ D.lo i ≤ l i)
    (hr : ∀ i ∈ U, r i ≤ y ∧ r i ≤ D.hi i) (B : α) :
    let F := cell (D.grid a b) a B D.load t
    ∑ i ∈ U, D.mass i * (F (r i) - F (l i)) ≤ B * (F y - F x) := by
  dsimp only
  by_cases hb : D.load t ≤ B
  · have hm : Monotone (cell (D.grid a b) a B D.load t) := cell_mono ((D.mesh h).lower _ ht)
    have hne := sub_nonneg.mpr (hm hxy)
    apply le_trans _ (mul_le_mul_of_nonneg_right hb hne)
    unfold load
    rw [sum_mul]
    refine le_trans (b := ∑ i ∈ U, (if D.lo i < t ∧ t ≤ D.hi i then D.mass i else 0) *
        (cell (D.grid a b) a B D.load t y - cell (D.grid a b) a B D.load t x)) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      split
      · exact mul_le_mul_of_nonneg_left (sub_le_sub (hm (hr i hi).1) (hm (hl i hi).1))
          (hw i (hU hi))
      · rename_i hn
        rw [zero_mul]
        apply mul_nonpos_of_nonneg_of_nonpos (hw i (hU hi))
        apply sub_nonpos.mpr
        apply (hm (hr i hi).2).trans
        apply le_trans _ (hm (hl i hi).2)
        simpa only [cell,ite_eq_left hb] using D.unmarked_width h ht (hU hi) hn
    · refine sum_le_sum_of_subset_of_nonneg hU fun i hi _ => mul_nonneg ?_ hne
      split
      · exact hw _ hi
      · exact le_rfl
  · simp [cell,hb]

theorem retained_load (h : a ≤ b) (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i)
    (hU : U ⊆ D.labels) (hxy : x ≤ y)
    (hl : ∀ i ∈ U, x ≤ l i ∧ D.lo i ≤ l i)
    (hr : ∀ i ∈ U, r i ≤ y ∧ r i ≤ D.hi i) (B : α) :
    let F := D.trim a b B
    ∑ i ∈ U, D.mass i * (F (r i) - F (l i)) ≤ B * (F y - F x) := by
  simp only [trim,retained,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun _ ht => D.cell_load h ht hw hU hxy hl hr B

def profile (a b B s : α) (x : α) := s * D.trim a b B x

theorem profile_load {s : α} (hs : 0 ≤ s) (h : a ≤ b)
    (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i) (hU : U ⊆ D.labels) (hxy : x ≤ y)
    (hl : ∀ i ∈ U, x ≤ l i ∧ D.lo i ≤ l i)
    (hr : ∀ i ∈ U, r i ≤ y ∧ r i ≤ D.hi i) (B : α) :
    let F := D.profile a b B s
    ∑ i ∈ U, D.mass i * (F (r i) - F (l i)) ≤ B * (F y - F x) := by
  have he := mul_le_mul_of_nonneg_left (D.retained_load h hw hU hxy hl hr B) hs
  rw [mul_sum] at he
  simp only [profile,← mul_sub]
  simpa only [mul_left_comm s] using he

theorem charged_mass {s R : α} (hs : 0 ≤ s) (h : a ≤ b)
    (hw : ∀ i ∈ D.labels, 0 ≤ D.mass i) (hU : U ⊆ D.labels) (hxy : x ≤ y)
    (hl : ∀ i ∈ U, x ≤ l i ∧ D.lo i ≤ l i)
    (hr : ∀ i ∈ U, r i ≤ y ∧ r i ≤ D.hi i)
    (hR : 0 < R)
    (hc : ∀ i ∈ U, R ≤ D.profile a b B s (r i) - D.profile a b B s (l i)) :
    ∑ i ∈ U, D.mass i ≤ B * (D.profile a b B s y - D.profile a b B s x) / R := by
  apply (le_div_iff₀ hR).mpr
  rw [sum_mul]
  exact le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc _ hi) (hw _ (hU hi)))
    (D.profile_load hs h hw hU hxy hl hr B)

end KiwiLean.R412.Threshold.Marking
