import KiwiLean.P4a.OrdinaryGram

/-! Uniform projected determinant and definiteness in the ordinary branch. -/
namespace KiwiLean.P4a
open Real Matrix Finset
noncomputable section

variable {H t : ℝ}

theorem ordinary_innovation (H t : ℝ) (s : Finset ℕ) :
    1 - ordinaryProjected H t s * (ordinaryProjected H t s)ᵀ =
      diagonal (fun i : ↥s ↦ 1 - exp (-(ordinaryRate H i.val)*t)^2) := by
  rw [ordinaryProjected,diagonal_transpose,diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j <;> simp [one_apply,h,sq]

theorem ordinary_posDef (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 < t) (s : Finset ℕ) :
    (joint (ordinaryProjected H t s)).PosDef := by
  apply joint_posDef
  rw [ordinary_innovation]
  exact PosDef.diagonal (fun i ↦ decay_gap (h₀.trans_le (ordinaryRate_ge h₁ i)) ht)

theorem ordinary_det_uniform (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Finset ℕ, c ≤ (joint (ordinaryProjected H t s)).det := by
  let v (i : ℕ) := exp (-(ordinaryRate H i)*t)^2
  have hs : Summable v := by
    apply (summable_nat_add_iff 2).mp
    exact fast_square (by linarith : H < 1) ht
  have hu (i : ℕ) : v i ≤ exp (-H*t)^2 := by
    exact pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (ordinaryRate_ge h₁ i)) ht.le)) _
  have hx := sub_pos.mp (decay_gap h₀ ht)
  refine ⟨exp (-((∑' i, v i)/(1-exp (-H*t)^2))),exp_pos _,?_⟩
  intro s
  rw [joint,det_fromBlocks_one₁₁,ordinary_innovation,det_diagonal]
  exact (finite_product_bound hs (fun _ ↦ sq_nonneg _) hu hx s).trans_eq
    (Finset.prod_attach s (fun i ↦ 1 - v i)).symm

#print axioms ordinary_posDef
#print axioms ordinary_det_uniform
end
end KiwiLean.P4a
