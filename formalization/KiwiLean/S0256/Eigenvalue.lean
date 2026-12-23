module

public import KiwiLean.S0256.SignAverage
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology Matrix.Norms.L2Operator

noncomputable section

def IsRealEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  ∃ x : ι → ℝ, x ≠ 0 ∧ A.mulVec x = r • x

theorem isRealEigenvalue_iff_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ℝ) :
    IsRealEigenvalue A r ↔ A.charpoly.IsRoot r := by
  have hscalar (x : ι → ℝ) : (Matrix.scalar ι r).mulVec x = r • x := by
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨x, hx, hAx⟩
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hx, ?_⟩
    rw [Matrix.sub_mulVec, hscalar, hAx, sub_self]
  · intro h
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at h
    obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine ⟨x, hx, ?_⟩
    rw [Matrix.sub_mulVec, hscalar] at hzero
    exact (sub_eq_zero.mp hzero).symm

theorem charpoly_eval_pos_of_eigenvalues_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {s : ℝ}
    (h : ∀ r, IsRealEigenvalue A r → r < s) :
    0 < A.charpoly.eval s := by
  apply Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
  · intro y hy
    exact h y ((isRealEigenvalue_iff_isRoot_charpoly A y).mpr hy)
  · rw [(Matrix.charpoly_monic A).leadingCoeff]
    exact zero_le_one

theorem normalized_det_pos_of_charpoly_eval_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {s : ℝ} (hs : 0 < s)
    (h : 0 < A.charpoly.eval s) :
    0 < (1 - s⁻¹ • A).det := by
  have hscalar : Matrix.scalar ι s = s • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.scalar_apply, Matrix.smul_apply, hij]
  have hmat : 1 - s⁻¹ • A = s⁻¹ • (Matrix.scalar ι s - A) := by
    rw [smul_sub, hscalar, smul_smul]
    simp [ne_of_gt hs]
  rw [hmat, Matrix.det_smul, ← Matrix.eval_charpoly]
  exact mul_pos (pow_pos (inv_pos.mpr hs) _) h

theorem det_sub_diagonal_mul_lower_bound_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) (hS : ∀ i, S i = 1 ∨ S i = -1)
    {a r : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hbound : ∀ (q : ι → Fin 2) (mu : ℝ),
      IsRealEigenvalue (Matrix.diagonal (fun i => signValue (q i)) * A) mu → |mu| ≤ a) :
    (r - a) ^ Fintype.card ι ≤
      (r • (1 : Matrix ι ι ℝ) - Matrix.diagonal S * A).det := by
  apply det_sub_diagonal_mul_lower_bound_of_forall A S hS ha har
  intro s hs q
  have hchar : 0 < (Matrix.diagonal (fun i => signValue (q i)) * A).charpoly.eval s := by
    apply charpoly_eval_pos_of_eigenvalues_lt
    intro mu hmu
    exact (le_abs_self mu).trans_lt ((hbound q mu hmu).trans_lt hs)
  simpa only [Matrix.mul_smul] using
    normalized_det_pos_of_charpoly_eval_pos
      (Matrix.diagonal (fun i => signValue (q i)) * A) (ha.trans_lt hs) hchar

end

end KiwiLean.S0256
