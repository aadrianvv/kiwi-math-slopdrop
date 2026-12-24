import KiwiLean.R189.StableFullCovolume
import KiwiLean.R189.SharpPeelScales

/-!
# R189 small peels: exact reverse-Minkowski initialization interface

SMALL-PEELS.md §2.1 calls reverse Minkowski at the literal width
1/(10(log r+2)) for the selected determinant-one factor and its
integral dual. All required intrinsic covolume hypotheses are
proved here. Only the Gaussian estimate itself is an explicit input.
-/

noncomputable section

open Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.MatchedZeroLayer
open KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope KiwiLean.R189.PreimageCovolume
open KiwiLean.R189.FactorDilation KiwiLean.R189.NormalizedStable
open KiwiLean.R189.StableFullCovolume KiwiLean.R189.SharpPeelScales

namespace KiwiLean.R189.SharpInitialization

universe u

/-- A proved supplier must provide this actual Gaussian inequality.
This is a proposition, not an axiom or a claimed native theorem. -/
def UnitReverseMinkowski : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L],
    0 < finrank ℝ F → borelCovolume L = 1 → AllSublatticeUnitCovolume L →
      theta L (reverseMinkowskiRadius (finrank ℝ F)) 0 ≤ 3 / 2

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual normalized least-slope factor and its intrinsic dual
are unit determinant and satisfy the full all-sublattice floor. -/
theorem normalized_factor_unit_stability (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (pPositive : 0 < finrank ℝ P.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R) :
    let α := normalizedSlope L P
    let aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
    let N := normalizedLattice (latticeIn L P.1) α aPositive
    borelCovolume N = 1 ∧ AllSublatticeUnitCovolume N ∧
      borelCovolume (integralDual N) = 1 ∧ AllSublatticeUnitCovolume (integralDual N) := by
  intro α aPositive N
  have unit := minimumSlope_normalized_covolume_one L P pPositive
  have stable := minimumSlope_normalized_primitive_unit L P minimum
  let : DiscreteTopology (integralDual N) := integralDual_discrete N
  have dual := integralDual_primitive_unit N unit stable
  exact ⟨unit, all_sublattice_unit_of_primitive N stable, dual.1,
    all_sublattice_unit_of_primitive (integralDual N) dual.2⟩

/-- Apply exactly the same external statement at the actual rank to
the actual primal and dual stable factor. No weaker norm surrogate. -/
theorem normalized_factor_reverse_masses (supplier : UnitReverseMinkowski.{u})
    (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (pPositive : 0 < finrank ℝ P.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R) :
    let α := normalizedSlope L P
    let aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
    let N := normalizedLattice (latticeIn L P.1) α aPositive
    theta N (reverseMinkowskiRadius (finrank ℝ P.1)) 0 ≤ 3 / 2 ∧
      theta (integralDual N) (reverseMinkowskiRadius (finrank ℝ P.1)) 0 ≤ 3 / 2 := by
  intro α aPositive N
  let : DiscreteTopology (integralDual N) := integralDual_discrete N
  let : IsZLattice ℝ (integralDual N) := integralDual_isZLattice N
  obtain ⟨unit, all, dualUnit, dualAll⟩ := normalized_factor_unit_stability L P pPositive minimum
  exact ⟨supplier P.1 N pPositive unit all,
    supplier P.1 (integralDual N) pPositive dualUnit dualAll⟩

/-- Exact conditional initialization at the shared source radius,
uniform for any ambient rank bound n on the selected factor. -/
theorem normalized_factor_start_masses (supplier : UnitReverseMinkowski.{u})
    (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (pPositive : 0 < finrank ℝ P.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R)
    {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10) (n : ℕ) (dimLe : finrank ℝ P.1 ≤ n) :
    let α := normalizedSlope L P
    let aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
    let N := normalizedLattice (latticeIn L P.1) α aPositive
    theta N (sharpStart β n) 0 ≤ 2 ∧ theta (integralDual N) (sharpStart β n) 0 ≤ 2 := by
  intro α aPositive N
  have supplied := normalized_factor_reverse_masses supplier L P pPositive minimum
  exact initialize_sharp_masses N βPositive βLe n pPositive dimLe supplied.1 supplied.2

end KiwiLean.R189.SharpInitialization
