import KiwiLean.R189.ReverseMinkowskiCoordinates
import KiwiLean.R189.ReverseMinkowskiWidthBridge
import KiwiLean.R189.StableExterior

/-!
# R189: the remaining coordinate reverse-Minkowski contract

The remaining supplier can be stated literally in the coordinate
convention of the stronger-width formal source: integer rank,
square root of the Gram determinant in every real span, and the
actual centered Gaussian sum. This is a conditional interface only.
-/

noncomputable section

open MeasureTheory Module
open scoped Matrix InnerProductSpace
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.StableExterior
open KiwiLean.R189.PreimageCovolume KiwiLean.R189.StableMinima KiwiLean.R189.StableFullCovolume
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpInitialization
open KiwiLean.R189.ReverseMinkowskiCoordinates KiwiLean.R189.ReverseMinkowskiWidthBridge

namespace KiwiLean.R189.ReverseMinkowskiSupplierContract

/-- Exact equality with the conventional Gram determinant covolume in a
real span, not an ambient determinant of a lower-rank lattice. -/
theorem covolume_eq_sqrt_basis_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (K : Submodule ℤ S) [DiscreteTopology K] [IsZLattice ℝ K]
    {r : ℕ} (b : Basis (Fin r) ℤ K) :
    borelCovolume K =
      Real.sqrt (Matrix.gram ℝ (fun i => ((b i : S) : E))).det := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let w := exteriorPower.ιMulti ℝ r (fun i => ((b i : S) : E))
  have norm : ‖w‖ = borelCovolume K := exterior_wedge_norm_eq_covolume S K b
  have square : ‖w‖ ^ 2 = (Matrix.gram ℝ (fun i => ((b i : S) : E))).det := by
    rw [← real_inner_self_eq_norm_sq]
    exact exteriorPower.inner_ιMulti_self _
  rw [← norm, ← square, Real.sqrt_sq (norm_nonneg _)]

/-- Centered theta literally equals the norm-divided-by-width Gaussian
subtype sum, used by the coordinate proof supplier. -/
theorem theta_eq_scaled_norm_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (s : ℝ) :
    theta L s 0 = ∑' x : L, Real.exp (-Real.pi * (‖(x : E)‖ / s) ^ 2) := by
  rw [theta_eq_tsum_weight]
  refine tsum_congr fun x => ?_
  unfold gaussianWeight
  congr 1
  rw [div_pow]
  ring

/-- Integer basis identification between a sublattice in the original
space and the same vectors in its own real span. -/
def latticeInRealSpanEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℤ E) : latticeIn K (Submodule.span ℝ (K : Set E)) ≃ₗ[ℤ] K where
  toFun x := ⟨(x.1 : E), x.2⟩
  invFun x := ⟨⟨(x : E), Submodule.subset_span x.2⟩, x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact Gram formula using any actual integer basis of the original
possibly lower-rank sublattice; in particular its chosen finBasis. -/
theorem intrinsic_covolume_eq_original_basis_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℤ E) [DiscreteTopology K]
    {r : ℕ} (b : Basis (Fin r) ℤ K) :
    borelCovolume (latticeIn K (Submodule.span ℝ (K : Set E))) =
      Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  let S := Submodule.span ℝ (K : Set E)
  let M := latticeIn K S
  let : IsZLattice ℝ M := ⟨latticeIn_realSpan_span_top K⟩
  let c := b.map (latticeInRealSpanEquiv K).symm
  exact covolume_eq_sqrt_basis_gram S M c

/-- Exact raw provider Gaussian spelling. -/
theorem theta_eq_provider_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (s : ℝ) :
    theta L s 0 = ∑' x : L, Real.exp (-Real.pi * (‖(x : E)‖ ^ 2 / s ^ 2)) := by
  rw [theta_eq_scaled_norm_sum]
  exact tsum_congr fun x => by rw [div_pow]

/-- The integer lattice rank required by the coordinate theorem is
exactly the displayed ambient dimension. -/
theorem coordinate_lattice_integer_rank {r : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
    [DiscreteTopology L] [IsZLattice ℝ L] : finrank ℤ L = r :=
  (ZLattice.rank ℝ L).trans finrank_euclideanSpace_fin

/-- The narrower remaining real source contract, with no universe
or width change left for the external proof to supply. -/
def CoordinateStrongerSupplier : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L],
      AllSublatticeUnitCovolume L →
      ∀ t : ℝ, 0 < t → 130 * Real.log ((r : ℝ) + 1) ≤ t ^ 2 →
        (∑' x : L, Real.exp (-Real.pi * (‖(x : EuclideanSpace ℝ (Fin r))‖ ^ 2 / (1 / t) ^ 2))) ≤ 3 / 2

universe u

/-- Given an actual source proof of the coordinate statement at the
stronger width, the exact Kiwi initialization follows in any universe. -/
theorem unitSupplier_of_coordinate_stronger (supplier : CoordinateStrongerSupplier) :
    UnitReverseMinkowski.{u} := by
  apply unitSupplier_of_euclidean
  intro r rPositive L _ _ _ all
  have width := literal_parameter_admissible rPositive
  let t := 10 * (Real.log (r : ℝ) + 2)
  have mass := supplier r rPositive L all t width.1 width.2
  rw [theta_eq_provider_sum]
  exact mass

end KiwiLean.R189.ReverseMinkowskiSupplierContract
