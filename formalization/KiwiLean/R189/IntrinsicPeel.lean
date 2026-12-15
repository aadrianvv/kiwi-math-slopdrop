import KiwiLean.R189.IntrinsicProjection
import KiwiLean.R189.WindingPeel

/-!
# Push the selected R189 peel into its own Euclidean space

This is the bridge from (7) and the following relative-dual assertion
to the intrinsic projected object used in §3. It does not claim a
covolume transport identity, a subsequent match, or an iteration.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingShell KiwiLean.R189.WindingPeel
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.IntrinsicProjection

namespace KiwiLean.R189.IntrinsicPeel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The genuine selected vector lies in the length shell and is
saturated primitive; the next lattice has intrinsic rank h−1, is
discrete and spanning, and has small primal and dual masses at s. -/
theorem exists_primitive_intrinsic_peel (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ∃ v ∈ goodShell L B, SaturatedLine L v.1 ∧
      let plane := realNormalPlane (v.1 : E)
      let next := intrinsicProject L (v.1 : E)
      Module.finrank ℝ plane = Module.finrank ℝ E - 1 ∧
        DiscreteTopology next ∧ Submodule.span ℝ (next : Set plane) = ⊤ ∧
        theta next s 0 < 2 ∧ theta (integralDual next) s 0 ≤ 2 := by
  obtain ⟨v, shell, _, saturated, small⟩ :=
    exists_primitive_in_shell_projected_small L P covolumeLower massL massDual
  have vNonzero : (v.1 : E) ≠ 0 := fun hz => v.2 (Subtype.ext hz)
  refine ⟨v, shell, saturated, realNormalPlane_finrank vNonzero,
    intrinsicProject_discrete L v.1 vNonzero, intrinsicProject_span_top L vNonzero, ?_, ?_⟩
  · rw [intrinsic_theta_eq_ambient L vNonzero]
    exact small
  · rw [intrinsic_dual_theta_eq_ambient L vNonzero, ← dual_project]
    exact projected_relative_dual_mass_le L P massDual (v.1 : E)

end KiwiLean.R189.IntrinsicPeel
