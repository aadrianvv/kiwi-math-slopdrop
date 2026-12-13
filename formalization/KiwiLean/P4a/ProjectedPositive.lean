import KiwiLean.P4a.ProjectedDet
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Positive definiteness, not just determinant positivity, of every
finite covariance compression. -/
namespace KiwiLean.P4a
open Matrix Real Finset
noncomputable section

variable {ι : Type} [DecidableEq ι]

theorem diagonal_slow_posDef {v : ι → ℝ} {a : ℝ} (hv : ∀ i, 0 < v i) (ha : 0 < a) :
    (triangular v 0 a).PosDef := by
  have he : (of fun (_ _ : Unit) ↦ a) = diagonal (fun _ : Unit ↦ a) := by
    ext i j; simp
  rw [triangular,he]
  change (fromBlocks (diagonal v) 0 0 (diagonal (fun _ : Unit ↦ a))).PosDef
  rw [fromBlocks_diagonal]
  apply PosDef.diagonal
  rintro (i|i)
  · exact hv i
  · exact ha

variable [Fintype ι]

theorem innovation_posDef (f d : ι → ℝ) (a : ℝ)
    (hf : ∀ i, 0 < 1 - (f i)^2) (hp : 0 < pivot f d a) :
    (1 - triangular f d a * (triangular f d a)ᵀ).PosDef := by
  rw [innovation_ldl f d a hf]
  have hi : Function.Injective (triangular 1 (eliminator f d) 1).vecMul := by
    rw [vecMul_injective_iff_isUnit,isUnit_iff_isUnit_det,triangular_det]
    simp
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (diagonal_slow_posDef hf hp).mul_mul_conjTranspose_same hi

theorem joint_posDef {A : Matrix ι ι ℝ} (h : (1 - A * Aᵀ).PosDef) :
    (joint A).PosDef := by
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have he := PosDef.fromBlocks₁₁ Aᵀ (1 : Matrix ι ι ℝ) (PosDef.one (n := ι))
  rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose,inv_one,
    Matrix.mul_one] at he
  apply (he.mpr h.posSemidef).posDef_iff_det_ne_zero.mpr
  rw [det_fromBlocks_one₁₁]
  exact h.det_pos.ne'

variable {H a w t : ℝ}

theorem projected_posDef (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) (s : Finset ℕ) :
    (joint (projected H a w t s)).PosDef := by
  apply joint_posDef
  apply innovation_posDef
  · exact fun i ↦ decay_gap (zero_lt_one.trans (rate_gt_one h₁ i)) ht
  · obtain ⟨hs,hb⟩ := schur_budget h₀ h₁ ha ha' hw ht
    apply sub_pos.mpr
    exact (Finset.sum_attach s (schurCost H a w t)).trans_lt
      ((hs.sum_le_tsum s (fun i _ ↦ schurCost_nonneg h₁ ht a w i)).trans_lt hb)

#print axioms innovation_posDef
#print axioms projected_posDef
end
end KiwiLean.P4a
