import KiwiLean.R189.SharpConditionalSeysen
import KiwiLean.R189.SharpInitialization

/-! # The sharp endpoint with exactly the unit reverse-Minkowski estimate as input -/

namespace KiwiLean.R189.SharpReverseMinkowskiEndpoint

open Module
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.SharpConditionalSeysen
  KiwiLean.R189.SharpInitialization

noncomputable section
universe u

theorem initialization_of_unit_reverse_minkowski (supplier : UnitReverseMinkowski.{u}) :
    SharpConditionalSeysen.SharpInitialization.{u} := by
  intro F _ _ _ X _ _ P positive minimum positiveSlope
  exact normalized_factor_reverse_masses supplier X P positive minimum

theorem sharp_polynomial_seysen_of_unit_reverse_minkowski (supplier : UnitReverseMinkowski.{u})
    {ε : ℝ} (εPositive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ) ^ (16 + ε) :=
  sharp_polynomial_seysen_of_initialization (initialization_of_unit_reverse_minkowski supplier) εPositive


/-- The quantitative fixed-beta companion with the original log power,
conditioned only on the same unit reverse-Minkowski input. -/
theorem sharp_polylog_seysen_of_unit_reverse_minkowski (supplier : UnitReverseMinkowski.{u})
    {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤
          C * (finrank ℝ E : ℝ) ^ (16 + 4 * β) *
            (Real.log ((finrank ℝ E : ℝ) + 2)) ^ (2 + 2 / β) :=
  sharp_polylog_seysen_of_initialization (initialization_of_unit_reverse_minkowski supplier)
    βPositive βLe

end
end KiwiLean.R189.SharpReverseMinkowskiEndpoint
