import KiwiLean.R404.BlockVariation

/-! A white horizontal crossing and a black vertical crossing can be
forced in two samples by changing colours only in the overlap of their
supporting strips. Conversely, open and closed shortcuts turn arbitrary
changes of an inner block into resampling changes on an enlarged block. -/
noncomputable section
namespace KiwiLean.R404.Block
open Set MeasureTheory
open scoped Classical
variable {α : Type*} [Fintype α] (p : Icc (0:ℝ) 1)

/-- The supports need only be disjoint outside the resampled block. -/
theorem loss_lower {A U V : Set (Board α)} {B S T : Set α} (common : S ∩ T ⊆ B)
    (yes : ∀ x ∈ U, ∀ y, EqOn x y S → y ∈ A)
    (no : ∀ x ∈ V, ∀ y, EqOn x y T → y ∉ A) :
    (finiteColorLaw p).real U * (finiteColorLaw p).real V ≤ loss p A B := by
  rw [← pair_prod,loss,← swap_weight p (T \ B)]
  apply eventWeight_mono (pair_nonneg p)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨yes _ hx _ ?_,no _ hy _ ?_⟩
  · intro i hi
    have out : i ∉ T \ B := fun h => h.2 (common ⟨hi,h.1⟩)
    simp [swap,refill,out]
  intro i hi
  by_cases h : i ∈ B <;> simp [swap,refill,h,hi]

theorem cover_lower {ι : Type*} (I : Finset ι) (D : ι → Set α)
    {A U V : Set (Board α)} {S T : Set α} (common : S ∩ T ⊆ ⋃ i ∈ I, D i)
    (yes : ∀ x ∈ U, ∀ y, EqOn x y S → y ∈ A)
    (no : ∀ x ∈ V, ∀ y, EqOn x y T → y ∉ A) :
    (finiteColorLaw p).real U * (finiteColorLaw p).real V ≤
      ∑ i ∈ I, (finiteColorLaw p).real (swing A (D i)) :=
  (loss_lower p common yes no).trans (loss_cover p A I D)

theorem swing_le_loss {A : Set (Board α)} {B C : Set α} {c : ℝ}
    (pos : ∀ x, c * sectionMass p (swing A B) C x ≤ sectionMass p A C x)
    (neg : ∀ x, c * sectionMass p (swing A B) C x ≤ sectionMass p Aᶜ C x) :
    c * (finiteColorLaw p).real (swing A B) ≤ 2 * loss p A C := by
  rw [← section_avg p _ C,loss_formula,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have full : sectionMass p A C x + sectionMass p Aᶜ C x = 1 := by
    unfold sectionMass
    rw [preimage_compl,measureReal_compl (Set.to_countable _).measurableSet,probReal_univ]
    ring
  have a : 0 ≤ sectionMass p A C x := measureReal_nonneg
  have b : 0 ≤ sectionMass p Aᶜ C x := measureReal_nonneg
  have step : c * sectionMass p (swing A B) C x ≤
      2 * (sectionMass p A C x * sectionMass p Aᶜ C x) := by
    have m := add_le_add (mul_le_mul_of_nonneg_right (pos x) b)
      (mul_le_mul_of_nonneg_right (neg x) a)
    rw [← mul_add, add_comm (sectionMass _ Aᶜ _ _), full,mul_one] at m
    linarith only [m]
  linarith only [mul_le_mul_of_nonneg_left step (colorWeight_nonneg p.2.1 p.2.2 x)]

#print axioms cover_lower
#print axioms swing_le_loss
end KiwiLean.R404.Block
