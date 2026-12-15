import KiwiLean.R189.CoarseAllLattices
import KiwiLean.R189.CoarseExponentArithmetic

/-!
# The polynomial Seysen bound of exponent 1441

This is the original coarse theorem for every finite-rank Euclidean
lattice, with one absolute constant. It is independent of the sharper
small-peels theorem highlighted in the ranking.
-/

namespace KiwiLean.R189.CoarsePolynomialSeysen

open Module LatticeGaussianPoisson CoarseAllLattices CoarseExponentArithmetic

universe u

theorem polynomial_seysen_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ)^1441 := by
  refine ⟨finalScalarConstant, finalScalarConstant_pos, ?_⟩
  intro E _ _ _ L _ _ positive
  obtain ⟨b, control⟩ := exists_basis_with_coarse_uniform_window E L
  refine ⟨b, fun i => (control i).trans ?_⟩
  exact qr_prefactor_mul_uniform_ratio_le (finrank ℝ E) positive

end KiwiLean.R189.CoarsePolynomialSeysen
