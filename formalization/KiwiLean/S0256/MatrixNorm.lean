module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

namespace KiwiLean.S0256

open Module
open scoped Matrix.Norms.L2Operator

noncomputable section

def euclideanCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)

def euclideanBasisVector {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single j (1 : ℝ))

theorem abs_det_le_prod_norm_euclideanCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j, ‖euclideanCol A j‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → E := euclideanCol A
  let o : Orientation ℝ E (Fin n) := b.toBasis.orientation
  let _ : Fact (Module.finrank ℝ E = n) := ⟨by simp [E]⟩
  have h := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  rwa [hdet] at h

theorem euclideanCol_eq_toEuclideanCLM_basisVector {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    euclideanCol A j = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (euclideanBasisVector j) := by
  rw [euclideanBasisVector, Matrix.toEuclideanCLM_toLp]
  ext i
  simp [euclideanCol, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem norm_euclideanCol_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ‖euclideanCol A j‖ ≤ ‖A‖ := by
  rw [euclideanCol_eq_toEuclideanCLM_basisVector]
  calc
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (euclideanBasisVector j)‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ * ‖euclideanBasisVector j‖ :=
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A |>.le_opNorm _
    _ = ‖A‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      simp [euclideanBasisVector]

theorem norm_diagonal_eq_one_of_sign {n : ℕ} [Nonempty (Fin n)] (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : ‖Matrix.diagonal s‖ = 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases hs i with hi | hi <;> rw [hi] <;> norm_num
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
    have h := norm_le_pi_norm s i
    have hi : ‖s i‖ = 1 := by
      rcases hs i with hi | hi <;> rw [hi] <;> norm_num
    rw [hi] at h
    exact h

theorem abs_eigenvalue_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hx : ‖x‖ = 1)
    (h : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x = r • x) : |r| ≤ ‖A‖ := by
  have hnorm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A |>.le_opNorm x
  rw [h, Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one, norm_smul, hx, mul_one,
    Real.norm_eq_abs] at hnorm
  exact hnorm

end

end KiwiLean.S0256
