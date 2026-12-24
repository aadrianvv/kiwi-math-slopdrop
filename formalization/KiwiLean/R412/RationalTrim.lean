import KiwiLean.R412.RetainedLoad
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators

/-!
# R412: the exact ordered-field implementation of the retained grid

No perturbation of thresholds is required. Rational comparison agrees
with the real cutoff even at endpoints where a mass enters or departs
a marked interval, or at a tie with the deletion budget.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Threshold.Marking

variable {I : Type*}

def asReal (D : Marking I ℚ) : Marking I ℝ where
  labels := D.labels
  mass i := D.mass i
  lo i := D.lo i
  hi i := D.hi i

theorem grid_cast (D : Marking I ℚ) (a b : ℚ) :
    (D.grid a b).image (fun t : ℚ => (t:ℝ)) = D.asReal.grid a b := by
  let S := (D.labels.image D.lo) ∪ (D.labels.image D.hi)
  have he : (D.asReal.labels.image D.asReal.lo) ∪ (D.asReal.labels.image D.asReal.hi) =
      S.image (fun t : ℚ => (t:ℝ)) := by
    unfold S
    rw [image_union,image_image,image_image]
    rfl
  rw [grid,grid,he,image_insert,filter_image]
  congr 2
  ext t
  simp [S]

lemma prev_cast (S : Finset ℚ) (a t : ℚ) :
    ((prev S a t : ℚ) : ℝ) = prev (S.image (fun r : ℚ => (r:ℝ))) a t := by
  apply le_antisymm
  · have hh : prev S a t ∈ insert a (S.filter (· < t)) := max'_mem _ (insert_nonempty _ _)
    rcases mem_insert.mp hh with he|h
    · rw [he]
      exact le_prev ..
    obtain ⟨hu,hv⟩ := mem_filter.mp h
    exact lower_prev _ (mem_image_of_mem _ hu) (by exact_mod_cast hv)
  have hh : prev (S.image (fun r : ℚ => (r:ℝ))) a t ∈
      insert (a:ℝ) ((S.image (fun r : ℚ => (r:ℝ))).filter (· < (t:ℝ))) := max'_mem _ (insert_nonempty _ _)
  rcases mem_insert.mp hh with he|h
  · rw [he]
    exact_mod_cast le_prev a t S
  obtain ⟨hu,hv⟩ := mem_filter.mp h
  obtain ⟨x,hx,he⟩ := mem_image.mp hu
  rw [← he] at hv ⊢
  exact_mod_cast lower_prev a hx (Rat.cast_lt.mp hv)

lemma load_cast (D : Marking I ℚ) (t : ℚ) :
    (D.load t:ℝ) = D.asReal.load t := by
  simp [load,asReal,Rat.cast_sum,apply_ite]

theorem trim_cast (D : Marking I ℚ) (a b B x : ℚ) :
    (D.trim a b B x:ℝ) = D.asReal.trim a b B x := by
  rw [trim,trim,retained,retained,← grid_cast,Rat.cast_sum,sum_image]
  · apply sum_congr rfl
    intro t _
    by_cases h : D.load t ≤ B <;> simp [cell,slice,← load_cast,h,prev_cast,Rat.cast_min]
  exact fun _ _ _ _ h => Rat.cast_inj.mp h

theorem profile_cast (D : Marking I ℚ) (a b B s x : ℚ) :
    (D.profile a b B s x:ℝ) = D.asReal.profile a b B s x := by
  rw [profile,profile,Rat.cast_mul,trim_cast]

#print axioms profile_cast
end KiwiLean.R412.Threshold.Marking
