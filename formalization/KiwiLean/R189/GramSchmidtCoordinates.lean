import KiwiLean.R189.PeelGramSchmidt
import KiwiLean.R189.ShearedCoordinateEndpoint

/-! # The actual orthonormal coordinates of a real Gram–Schmidt basis -/

namespace KiwiLean.R189.GramSchmidtCoordinates

open InnerProductSpace Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- Orthonormalization of the given real basis, not an arbitrary frame. -/
def frame (b : Basis (Fin n) ℝ E) : OrthonormalBasis (Fin n) ℝ E :=
  gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) (b : Fin n → E)

def length (b : Basis (Fin n) ℝ E) (i : Fin n) : ℝ :=
  ‖gramSchmidt ℝ (b : Fin n → E) i‖

def coefficient (b : Basis (Fin n) ℝ E) : Mat n ℝ :=
  fun i j => (frame b).repr (b j) i / length b i

omit [FiniteDimensional ℝ E] in
theorem length_pos (b : Basis (Fin n) ℝ E) (i : Fin n) :
    0 < length b i := norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent)

theorem repr_diagonal (b : Basis (Fin n) ℝ E) (i : Fin n) :
    (frame b).repr (b i) i = length b i := by
  let g := gramSchmidt ℝ (b : Fin n → E) i
  have nzg : g ≠ 0 := gramSchmidt_ne_zero i b.linearIndependent
  have pos : 0 < ‖g‖ := norm_pos_iff.mpr nzg
  have nz : gramSchmidtNormed ℝ (b : Fin n → E) i ≠ 0 :=
    (gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i
  have orth : PeelGramSchmidt.prefixSpan (b : Fin n → E) i ≤ (innerₗ E g).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr (gramSchmidt_inv_triangular ℝ (b : Fin n → E) hj)
  have residual : ⟪g, b i-g⟫_ℝ = 0 :=
    LinearMap.mem_ker.mp (orth (PeelGramSchmidt.sub_gramSchmidt_mem_prefix (b : Fin n → E) i))
  have inn : ⟪g, b i⟫_ℝ = ‖g‖ ^ 2 := by
    rwa [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at residual
  rw [OrthonormalBasis.repr_apply_apply, frame, gramSchmidtOrthonormalBasis_apply _ nz]
  change ⟪‖g‖⁻¹ • g, b i⟫_ℝ = ‖g‖
  rw [real_inner_smul_left, inn]
  field_simp

theorem coefficient_upper (b : Basis (Fin n) ℝ E) : UpperUnitriangular (coefficient b) := by
  intro i j hij
  have hi : j ≤ i := by
    change j.val < i.val + 1 at hij
    exact Fin.le_iff_val_le_val.mpr (by omega)
  rw [Matrix.sub_apply]
  rcases hi.eq_or_lt with rfl | lt
  · simp only [coefficient, repr_diagonal, div_self (length_pos b j).ne', Matrix.one_apply_eq, sub_self]
  · have h := gramSchmidtOrthonormalBasis_inv_triangular' (finrank_eq_card_basis b) (b : Fin n → E) lt
    change (frame b).repr (b j) i = 0 at h
    simp only [coefficient, h, zero_div, Matrix.one_apply_ne (ne_of_gt lt), sub_zero]

theorem repr_eq_length_mul (b : Basis (Fin n) ℝ E) (i j : Fin n) :
    (frame b).repr (b j) i = length b i * coefficient b i j := by
  dsimp [coefficient]
  rw [mul_comm, div_mul_cancel₀ _ (length_pos b i).ne']

end

end KiwiLean.R189.GramSchmidtCoordinates
