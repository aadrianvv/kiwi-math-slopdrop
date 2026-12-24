import KiwiLean.R412.AssignmentBin
import KiwiLean.R412.WeightedBins

/-!
# R412: the same crowd bound in either orientation

An affine chart can have a translated or reflected origin relative
to the final course. One global width-r bin then meets at most
three of the tested local bins. The bound is uniform over all
choices and all reorientations made after the draw.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples
open SplitTree

theorem neighboring {x y r : ℝ} (hr : 0 < r) (h : |x-y| ≤ r) :
    cell r y ∈ ({cell r x - 1,cell r x,cell r x + 1} : Finset ℤ) := by
  have hh : |x/r-y/r| ≤ 1 := by rw [← sub_div,abs_div,abs_of_pos hr,div_le_one hr]; exact h
  have ha : (cell r x:ℝ) < cell r y + 2 := by
    unfold cell
    linarith [Int.floor_le (x/r),Int.lt_floor_add_one (y/r),abs_le.mp hh]
  have hb : (cell r y:ℝ) < cell r x + 2 := by
    unfold cell
    linarith [Int.floor_le (y/r),Int.lt_floor_add_one (x/r),abs_le.mp hh]
  have ha' : cell r x < cell r y + 2 := by exact_mod_cast ha
  have hb' : cell r y < cell r x + 2 := by exact_mod_cast hb
  simp only [mem_insert,mem_singleton]
  omega

variable {X Ω A : Type*} [Fintype X] (w : X → ℝ) (R S : Ω → X → X → Prop)
  {σ : Ω} {r : ℝ} (p : X → ℝ) (active : X → Prop) {B : ℝ}

theorem three_bins (hn : 0 ≤ B) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, bucket w R σ x < B) (hr : 0 < r)
    (ha : ∀ x y, active x → active y → cell r (p x) = cell r (p y) → R σ x y)
    (hb : ∀ x y, S σ x y → active y ∧ |p x - p y| ≤ r) (x : X) :
    bucket w S σ x < 3*B := by
  let U := ({cell r (p x)-1,cell r (p x),cell r (p x)+1} : Finset ℤ)
  have he (k : ℤ) : ∃ t, ∀ y, active y → cell r (p y) = k → R σ t y := by
    by_cases ht : ∃ t, active t ∧ cell r (p t) = k
    · obtain ⟨t,ht,hu⟩ := ht
      exact ⟨t,fun y hy hy' => ha t y ht hy (hu.trans hy'.symm)⟩
    exact ⟨x,fun y hy hy' => False.elim (ht ⟨y,hy,hy'⟩)⟩
  choose t ht using he
  have nn (k : ℤ) (y : X) : 0 ≤ if R σ (t k) y then w y else 0 := by
    split
    · exact hw _
    · exact le_rfl
  calc
    bucket w S σ x ≤ ∑ k ∈ U, bucket w R σ (t k) := by
      unfold bucket
      rw [sum_comm (s := U)]
      refine sum_le_sum ?_
      intro y _
      by_cases hs : S σ x y
      · obtain ⟨hy,hp⟩ := hb _ _ hs
        rw [ite_eq_left hs]
        apply le_trans _ (single_le_sum (f := fun k => if R σ (t k) y then w y else 0)
          (fun k _ => nn k y) (show cell r (p y) ∈ U from neighboring hr hp))
        rw [ite_eq_left (ht _ _ hy rfl)]
      rw [ite_eq_right hs]
      exact sum_nonneg (fun k _ => nn k y)
    _ < ∑ _k ∈ U, B := sum_lt_sum_of_nonempty (show U.Nonempty from ⟨_,mem_insert_self ..⟩)
          (fun k _ => h (t k))
    _ ≤ 3*B := by
      have hh : U.card ≤ 3 := by
        exact (card_insert_le ..).trans (Nat.add_le_add_right
          ((card_insert_le ..).trans (by simp)) _)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hn

end KiwiLean.R412.Tuples
