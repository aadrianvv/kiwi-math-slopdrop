import KiwiLean.P4a.FiniteL2
import KiwiLean.P4a.OrdinaryDet

/-! Exact finite Gaussian square-density norms and uniform control
for both ordinary and mixed-sign branches of the Lamperti construction. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal
noncomputable section

variable {ι : Type} [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem joint_neg_add (A : Matrix ι ι ℝ) : joint A + joint (-A) = 1 + 1 := by
  rw [joint,joint,← fromBlocks_one (l := ι) (m := ι),fromBlocks_add,fromBlocks_add]
  simp

variable [Fintype ι]

theorem joint_neg_det (A : Matrix ι ι ℝ) : (joint (-A)).det = (joint A).det := by
  rw [joint,joint,det_fromBlocks_one₁₁,det_fromBlocks_one₁₁,transpose_neg,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg]

theorem joint_neg_posDef (h : (joint A).PosDef) : (joint (-A)).PosDef := by
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have he := PosDef.fromBlocks₁₁ Aᵀ (1 : Matrix ι ι ℝ) (PosDef.one (n := ι))
  rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose,inv_one,Matrix.mul_one] at he
  apply joint_posDef
  rw [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  apply (he.mp h.posSemidef).posDef_iff_det_ne_zero.mpr
  rw [← det_fromBlocks_one₁₁]
  exact h.det_pos.ne'

theorem joint_l2 (h : (joint A).PosDef) :
    (∫⁻ x, (likelihood (joint A) x)^2 ∂base (ι ⊕ ι)) = ENNReal.ofReal (joint A).det⁻¹ :=
  likelihood_l2 h (joint_neg_posDef h) (joint_neg_add A) (joint_neg_det A)

variable {H a w t : ℝ}

theorem projected_l2 (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∫⁻ x, (likelihood (joint (projected H a w t s)) x)^2 ∂base _) ≤ ENNReal.ofReal C := by
  obtain ⟨p,hp,hf⟩ := projected_det_uniform h₀ h₁ ha ha' hw ht
  refine ⟨p⁻¹,inv_pos.mpr hp,fun s ↦ ?_⟩
  rw [joint_l2 (projected_posDef h₀ h₁ ha ha' hw ht s)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using one_div_le_one_div_of_le hp (hf s))

theorem ordinary_l2 (h₀ : 0 < H) (h₁ : H ≤ 1/2) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∫⁻ x, (likelihood (joint (ordinaryProjected H t s)) x)^2 ∂base _) ≤ ENNReal.ofReal C := by
  obtain ⟨p,hp,hf⟩ := ordinary_det_uniform h₀ h₁ ht
  refine ⟨p⁻¹,inv_pos.mpr hp,fun s ↦ ?_⟩
  rw [joint_l2 (ordinary_posDef h₀ h₁ ht s)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div] using one_div_le_one_div_of_le hp (hf s))

#print axioms joint_l2
#print axioms projected_l2
#print axioms ordinary_l2
end
end KiwiLean.P4a.Finite
