import KiwiLean.PermutationCompression.Wave42_6MatrixFrames

namespace KiwiLean.Wave42_6
open scoped BigOperators Matrix.Norms.L2Operator
variable {α : Type*} [Fintype α] [DecidableEq α]

def matrixAdmissible {p : ℕ} (A : Matrix α (Fin p) ℝ) : Prop :=
  Matrix.transpose A * A = 1 ∧ ∀ j, ∑ k : α,A k j=0

noncomputable def matrixMean {p : ℕ} (A : Matrix α (Fin p) ℝ) : ℝ :=
  permMean (fun σ => ‖Matrix.transpose A * (permutationMatrix σ * A)‖)

noncomputable def matrixWorst (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) : ℝ :=
  sSup {z | ∃ A : Matrix α (Fin p) ℝ, matrixAdmissible A ∧ z=matrixMean A}

theorem matrixMean_frame {p : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ α)}
    (b : OrthonormalBasis (Fin p) ℝ V) : matrixMean (frameMatrix b)=compressionMean V := by
  unfold matrixMean compressionMean
  simp_rw [← compressionMatrix_eq_matrix_product,compressionMatrix_norm]

theorem matrixWorst_eq_worstMean (p : ℕ) : matrixWorst α p=worstMean α p := by
  unfold matrixWorst worstMean
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨A,⟨ho,hm⟩,rfl⟩
    obtain ⟨V,b,hV,hFrame⟩ := exists_frame_of_matrix A ho hm
    have H := frame_finrank b
    rw [Fintype.card_fin] at H
    exact ⟨V,⟨H,hV⟩,hFrame ▸ matrixMean_frame b⟩
  · rintro ⟨V,⟨hDim,hV⟩,rfl⟩
    subst p
    let b := stdOrthonormalBasis ℝ V
    exact ⟨frameMatrix b,⟨frame_orthonormal b,frame_centered b hV⟩,(matrixMean_frame b).symm⟩

theorem matrixWorst_order {p : ℕ} (hd : 2≤Fintype.card α) (hp1 : 0<p) (hp : p ≤ Fintype.card α-1) :
    (1:ℝ)/4096 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) ≤ matrixWorst α p ∧
    matrixWorst α p ≤ 2 * min 1 ((p:ℝ)/Real.sqrt (Fintype.card α)) := by
  rw [matrixWorst_eq_worstMean]
  exact worstMean_order hd hp1 hp

#print axioms matrixWorst_order
end KiwiLean.Wave42_6
