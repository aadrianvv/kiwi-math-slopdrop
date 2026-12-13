import KiwiLean.P4a.WhiteGram

/-! Ordinary (unfiltered) coordinates, including the Brownian index:
only the leading channel is observed at H = 1/2. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real Matrix
noncomputable section

def ordinaryProjected (H t : ℝ) (s : Finset ℕ) :=
  diagonal (fun i : ↥s ↦ exp (-(ordinaryRate H i.val)*t))

def ordinaryWhite (H : ℝ) (s : Finset ℕ) (i : ↥s) (n : ℕ) : ℝ → ℝ :=
  if n = i.val then impulse (ordinaryRate H n) else fun _ ↦ 0

def ordinary_weight (H : ℝ) (n : ℕ) :=
  if H = 1/2 then (if n = 0 then (1:ℝ) else 0) else ordinaryWeight H n

variable {H t : ℝ}

theorem ordinaryRate_ge (h₁ : H ≤ 1/2) (n : ℕ) : H ≤ ordinaryRate H n := by
  match n with
  | 0 => exact le_rfl
  | 1 => rw [ordinaryRate]; linarith
  | n+2 =>
    rw [ordinaryRate]
    exact (show H ≤ 1 by linarith).trans (rate_gt_one (by linarith) n).le

theorem ordinary_weight_nonneg (h₀ : 0 < H) (h₁ : H ≤ 1/2) (n : ℕ) :
    0 ≤ ordinary_weight H n := by
  unfold ordinary_weight
  split
  · split <;> norm_num
  · rename_i h
    exact (rough_weights h₀ (lt_of_le_of_ne h₁ h) n).1.le

theorem ordinary_weight_series (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 ≤ t) :
    HasSum (fun n ↦ ordinary_weight H n * exp (-(ordinaryRate H n)*t)) (corr H t) := by
  rcases h₁.eq_or_lt with h|h
  · subst H
    rw [corr_half]
    convert hasSum_ite_eq (0 : ℕ) (exp (-(1/2)*t)) using 1
    funext n
    by_cases hn : n = 0 <;> simp [ordinary_weight,hn,ordinaryRate]
  · simpa only [ordinary_weight,ite_eq_right h.ne] using ordinary_series h₀ h ht

theorem ordinary_weight_total (h₀ : 0 < H) (h₁ : H ≤ 1/2) :
    HasSum (ordinary_weight H) 1 := by
  simpa [corr_zero h₀] using ordinary_weight_series h₀ h₁ (le_refl 0)

theorem ordinary_gram (h₀ : 0 < H) (h₁ : H ≤ 1/2) (t : ℝ) (s : Finset ℕ) (i j : ↥s) :
    CrossKernel (ordinaryWhite H s i) (ordinaryWhite H s j) t (ordinaryProjected H t s i j) := by
  rw [ordinaryProjected,diagonal_apply]
  apply CrossKernel.single i.val
  · by_cases he : i = j
    · subst j
      simpa [ordinaryWhite] using shift_fast_fast (h₀.trans_le (ordinaryRate_ge h₁ i)) t
    · have hj : i.val ≠ j.val := fun h ↦ he (Subtype.ext h)
      simp only [ordinaryWhite,he,hj,ite_false,ite_true]
      exact Pairing.right_zero _
  · intro n hn
    simp only [ordinaryWhite,hn,ite_false]
    exact Pairing.left_zero _

theorem ordinaryProjected_zero (H : ℝ) (s : Finset ℕ) : ordinaryProjected H 0 s = 1 := by
  ext i j
  simp [ordinaryProjected,diagonal_apply,one_apply]

def ordinaryChannel (H : ℝ) (n : ℕ) (u : ℝ) :=
  √(ordinary_weight H n) * impulse (ordinaryRate H n) u

theorem ordinary_reconstruction (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 ≤ t) :
    CrossKernel (ordinaryChannel H) (ordinaryChannel H) t (corr H t) := by
  refine ⟨_,?_,ordinary_weight_series h₀ h₁ ht⟩
  intro n
  have hh := (((shift_fast_fast (h₀.trans_le (ordinaryRate_ge h₁ n)) t).scale
    (√(ordinary_weight H n))).symm.scale (√(ordinary_weight H n))).symm
  rw [← mul_assoc,Real.mul_self_sqrt (ordinary_weight_nonneg h₀ h₁ n)] at hh
  exact hh

#print axioms ordinary_gram
#print axioms ordinary_reconstruction
end
end KiwiLean.P4a
