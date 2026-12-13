import KiwiLean.P4a.SchurScale
import KiwiLean.P4a.OrdinaryDet

/-! The diagonal branch remains positive under a common enlargement
of its correlations as well. -/
namespace KiwiLean.P4a
open Real Matrix Finset
noncomputable section

variable {H t : ℝ}

theorem ordinary_det_le_one (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 < t) (s : Finset ℕ) :
    (joint (ordinaryProjected H t s)).det ≤ 1 := by
  rw [joint,det_fromBlocks_one₁₁,ordinary_innovation,det_diagonal]
  exact prod_le_one₀ (fun i _ ↦ (decay_gap (h₀.trans_le (ordinaryRate_ge h₁ i)) ht).le)
    (fun _ _ ↦ sub_le_self _ (sq_nonneg _))

theorem ordinary_expansion (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 < t) :
    ∃ c δ : ℝ, 1 < c ∧ 0 < δ ∧ ∀ s : Finset ℕ,
      (joint (c • ordinaryProjected H t s)).PosDef ∧
        δ ≤ (joint (c • ordinaryProjected H t s)).det := by
  let f (i : ℕ) := exp (-(ordinaryRate H i)*t)
  have hs : Summable (fun i ↦ (f i)^2) := by
    apply (summable_nat_add_iff 2).mp
    exact fast_square (by linarith : H < 1) ht
  have hu (i : ℕ) : (f i)^2 ≤ exp (-H*t)^2 :=
    pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (ordinaryRate_ge h₁ i)) ht.le)) _
  obtain ⟨c,ρ,hc⟩ := dilation_exists (sq_nonneg _) (sub_pos.mp (decay_gap h₀ ht))
    (le_refl 0) zero_lt_one
  obtain ⟨p,hp,hf⟩ := hc.product f hs hu
  refine ⟨c,p,hc.scale,hp,fun s ↦ ?_⟩
  let v (i : ↥s) := c * f i
  have he : c • ordinaryProjected H t s = diagonal v := by
    ext i j
    by_cases h : i = j <;> simp [ordinaryProjected,v,f,h]
  have hm : 1 - diagonal v * (diagonal v)ᵀ = diagonal (fun i ↦ 1 - (v i)^2) := by
    rw [diagonal_transpose,diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [one_apply,h,sq]
  have hv (i : ↥s) : 0 < 1 - (v i)^2 := by
    unfold v
    rw [mul_pow]
    exact hc.strict (hu i)
  rw [he]
  refine ⟨joint_posDef (by rw [hm]; exact PosDef.diagonal hv),?_⟩
  rw [joint,det_fromBlocks_one₁₁,hm,det_diagonal]
  exact (hf s).trans_eq (Finset.prod_attach s (fun i ↦ 1 - (c*f i)^2)).symm

#print axioms ordinary_expansion
end
end KiwiLean.P4a
