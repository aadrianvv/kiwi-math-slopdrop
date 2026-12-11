module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotReindex
public import KiwiLean.SpeyerP2aFullSupport.SpeyerWeightedCut

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped BigOperators Classical
variable {m n : ℕ}

noncomputable def axisWeight (u v : ℝ) (z : ℝˣ) (b : ℤ) : ℝ :=
  if b=1 then 1+u/(z:ℝ) else 1+v*(z:ℝ)

theorem axisWeight_bit {α : Type*} (u v : ℝ) (z : ℝˣ) (B : Set α) (i : α) :
    axisWeight u v z (bitVec B i) = if i∈B then 1+u/(z:ℝ) else 1+v*(z:ℝ) := by
  by_cases h : i∈B <;> simp [h,axisWeight,bitVec]

noncomputable def offPivotWeight {k : ℕ} (p : Fin (k+1)) (U : Fin (k+1) → ℝˣ)
    (u v : ℝ) (B : Set (Fin (k+1))) : ℝ :=
  ∏ i : Fin k, axisWeight u v (U (p.succAbove i)) (bitVec B (p.succAbove i))

theorem split_pivot_weight {k : ℕ} (p : Fin (k+1)) (U : Fin (k+1) → ℝˣ)
    (u v : ℝ) (B : Set (Fin (k+1))) :
    (∏ i, axisWeight u v (U i) (bitVec B i)) =
      axisWeight u v (U p) (bitVec B p) * offPivotWeight p U u v B :=
  Fin.prod_univ_succAbove _ p

theorem merge_off_pivot_weight
    (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ)
    (u v : ℝ) (δ : ℤ) (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) (F : Set (Fin (m+n+1)))
    (H : bitVec F = mergedBits p q r δ B C) :
    offPivotWeight r T u v F =
      offPivotWeight p (pivotTorusLeft p r T) u v B * offPivotWeight q (pivotTorusRight q r T) u v C := by
  unfold offPivotWeight
  rw [H]
  simp only [mergedBits, Fin.insertNth_apply_succAbove]
  rw [← finSumFinEquiv.prod_comp]
  rw [Fintype.prod_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,pivotLeft_char,pivotRight_char,
    Function.comp_apply,pivotIndexLeft_off,pivotIndexRight_off]

theorem contraction_pivot_weight {k : ℕ} (r : Fin (k+1)) (T : Fin (k+1) → ℝˣ)
    (u v : ℝ) (F : Set (Fin (k+1))) :
    (∏ i : Fin k, axisWeight u v ((T ∘ r.succAbove) i) (bitVec (r.succAbove ⁻¹' F) i)) =
      offPivotWeight r T u v F := rfl

#print axioms merge_off_pivot_weight
end KiwiLean.Speyer.Structure
