import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem finite_box_axis_sum_zero {σ α : Type*} [Fintype σ] [Fintype α]
    (i : σ) (f : α→ℚ) (hf : ∑ a,f a=0) :
    ∑ y : σ→α,f (y i)=0 := by
  classical
  let e := Equiv.piSplitAt i (fun _ : σ => α)
  calc
    _ = ∑ z : α × ({j : σ // j≠i}→α),f z.1 := by
      exact Fintype.sum_equiv e _ _ (fun y => rfl)
    _ = 0 := by
      rw [Fintype.sum_prod_type,show
        (∑ a : α,∑ _ : {j : σ // j≠i}→α,f a) =
        (Fintype.card ({j : σ // j≠i}→α):ℚ)*(∑ a : α,f a) from by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]]
      rw [hf,mul_zero]

/-- Fixed contribution plus independent zero-mean competitors cannot stay
above a stricter lower bound throughout the full phase box. -/
theorem finite_box_separates_direction {σ α ι : Type*} [Fintype σ] [Fintype α] [Nonempty α]
    (I : Finset ι) (axis : ι→σ) (g : ι→α→ℚ)
    (h : ∀ i∈I,∑ a,g i a=0) (b L : ℚ)
    (hL : ∀ y : σ→α,L≤b+∑ i∈I,g i (y (axis i))) :
    L≤b := by
  classical
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hL y)
  rw [Finset.sum_add_distrib] at H
  have he : (∑ y : σ→α,∑ i∈I,g i (y (axis i)))=∑ i∈I,∑ y : σ→α,g i (y (axis i)) := Finset.sum_comm
  rw [he] at H
  have hz : (∑ i∈I,∑ y : σ→α,g i (y (axis i)))=0 :=
    Finset.sum_eq_zero (fun i hi => finite_box_axis_sum_zero (axis i) (g i) (h i hi))
  simp only [hz,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  exact le_of_mul_le_mul_left H (by positivity : 0<(Fintype.card (σ→α):ℚ))

#print axioms finite_box_separates_direction
end KiwiLean.P3a
