import KiwiLean.R189.LRRProofInterface
import KiwiLean.R189.SharpReverseMinkowskiEndpoint
import QL.Lattice.ReverseMinkowski.Bound

/-! # The sharp Seysen bounds from the actual reverse-Minkowski proof

The original provider is the Apache-licensed formalization of the
Letwin–Reis–Rothvoss reverse-Minkowski estimate. The optional vendor
source includes its original LICENSE and NOTICE. No claim of a
polynomial-time algorithm is made. -/
namespace KiwiLean.R189.SeysenFromLRR
noncomputable section
open Module
open R189.LatticeGaussianPoisson R189.SharpInitialization
open R189.SharpReverseMinkowskiEndpoint R189.LRRProofInterface

theorem exact_lrr_gaussian_bound : DonorGaussianBound := by
  intro F _ _ _ L t discrete stable positive width
  exact QL.ReverseMinkowski.gaussianMass_le discrete stable positive width

universe u
theorem sharp_polynomial_seysen {ε : ℝ} (εPositive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ) ^ (16 + ε) :=
  sharp_polynomial_seysen_of_unit_reverse_minkowski
    (unit_supplier_of_authentic_donor exact_lrr_gaussian_bound) εPositive

theorem sharp_polylog_seysen {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤
          C * (finrank ℝ E : ℝ) ^ (16 + 4 * β) *
            (Real.log ((finrank ℝ E : ℝ) + 2)) ^ (2 + 2 / β) :=
  sharp_polylog_seysen_of_unit_reverse_minkowski
    (unit_supplier_of_authentic_donor exact_lrr_gaussian_bound) βPositive βLe


end
end KiwiLean.R189.SeysenFromLRR
