import KiwiLean.PermutationCompression.Wave42_6Blocks

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α] {p h : ℕ}

local notation "E" => EuclideanSpace ℝ α
local notation "T" => Fin p × Fin h × Bool

omit [DecidableEq α] in
theorem sum_on_blockSupport (e : T ↪ α) (F : α → ℝ)
    (hF : ∀ a∉blockSupport e, F a=0) :
    (∑ a : α,F a) = ∑ z : T,F (e z) := by
  rw [← Finset.sum_map]
  exact (Finset.sum_subset (Finset.subset_univ (blockSupport e)) (fun a _ h => hF a h)).symm

theorem blockVector_sum_zero (e : T ↪ α) (i : Fin p) :
    (∑ a : α, blockVector e i a) = 0 := by
  rw [sum_on_blockSupport e _ (fun a ha => blockVector_outside e i ha)]
  simp only [Fintype.sum_prod_type,blockVector_at,Fintype.sum_bool]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hk : i=k
  · simp only [hk,ite_true,Bool.false_eq_true,ite_false,neg_div,neg_add_cancel]
  · simp [hk]

theorem blockVector_orthonormal (e : T ↪ α) (hh : 0<h) :
    Orthonormal ℝ (blockVector e) := by
  rw [orthonormal_iff_ite]
  intro i k
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rw [sum_on_blockSupport e _ (fun a ha => by rw [blockVector_outside e i ha,zero_mul])]
  simp only [Fintype.sum_prod_type,blockVector_at,Fintype.sum_bool]
  by_cases H : i=k
  · subst k
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true,Bool.false_eq_true,ite_false,neg_div,neg_mul_neg]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hR : (0:ℝ)<2*h := by exact_mod_cast (show 0<2*h by omega)
      have hs : Real.sqrt (2*h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      rw [← mul_div_mul_comm,one_mul,Real.mul_self_sqrt hR.le]
      field_simp
      ring
    · intro z _ hZ
      have hZ' : i≠z := Ne.symm hZ
      simp [hZ']
    · simp
  · simp only [ite_eq_right H]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : i=z
    · have hK : k≠z := by intro h; exact H (hz.trans h.symm)
      simp [hK]
    · simp [hz]

#print axioms blockVector_orthonormal
end KiwiLean.Wave42_6
