import KiwiLean.R189.ReverseMinkowskiSupplierContract
import PaperDefs.Common.Lattices

/-! Coordinate compatibility with the authentic LRR provider definitions.
This adapter handles the hypotheses and normalization; the named consumer imports the provider proof. -/
namespace KiwiLean.R189.LRRProofInterface

noncomputable section
open MeasureTheory Module
open scoped InnerProductSpace
open R189.StableFullCovolume R189.StableMinima R189.PreimageCovolume R189.MatchedProjection
open R189.ReverseMinkowskiSupplierContract R189.SharpInitialization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem authentic_covolume (K : Submodule ℤ E) [DiscreteTopology K] :
    QL.Euclid.covolume K = borelCovolume (latticeIn K (Submodule.span ℝ (K : Set E))) := by
  classical
  unfold QL.Euclid.covolume
  rw [dite_eq_left (show Module.Free ℤ K ∧ Module.Finite ℤ K from ⟨inferInstance, inferInstance⟩)]
  exact (intrinsic_covolume_eq_original_basis_gram K (Module.finBasis ℤ K)).symm

theorem donor_stable_of_original (L : Submodule ℤ E) [DiscreteTopology L]
    (floor : AllSublatticeUnitCovolume L) :
    ∀ K ≤ L, 1 ≤ QL.Euclid.covolume K := by
  intro K inside
  let _ : DiscreteTopology K := DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology L))
    (show (K : Set E) ⊆ (L : Set E) from inside)
  rw [authentic_covolume]
  exact floor K inside

/-- The actual donor theorem type, retaining its exact definitions. -/
def DonorGaussianBound : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ F) (t : ℝ) (_ : QL.Euclid.IsDiscreteLattice L)
    (_ : ∀ K ≤ L, 1 ≤ QL.Euclid.covolume K) (_ : 0 < t)
    (_ : 130 * Real.log (QL.latticeRank L + 1) ≤ t ^ 2),
      QL.gaussianMass (1 / t) (L : Set F) ≤ 3 / 2

theorem coordinate_supplier_of_authentic_donor (mass : DonorGaussianBound) :
    CoordinateStrongerSupplier := by
  intro r _ L _ _ floor t ht wide
  have rk : QL.latticeRank L = r := coordinate_lattice_integer_rank L
  have h := mass (EuclideanSpace ℝ (Fin r)) L t inferInstance
    (donor_stable_of_original L floor) ht (by simpa only [rk] using wide)
  exact h

universe u
theorem unit_supplier_of_authentic_donor (mass : DonorGaussianBound) : UnitReverseMinkowski.{u} :=
  unitSupplier_of_coordinate_stronger (coordinate_supplier_of_authentic_donor mass)

end
end KiwiLean.R189.LRRProofInterface
