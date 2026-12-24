import KiwiLean.R189.SharpInitialization

/-!
# R189 small peels: match the stronger reverse-Minkowski width convention

The actual narrower proof supplier found in the Lean source archive
uses t²≥130 log(r+1) and Gaussian width 1/t. The literal Kiwi radius
uses t=10(log r+2), which meets that test. This module proves just
the compatibility; the stronger Gaussian inequality stays explicit.
-/

noncomputable section

open Module
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.PreimageCovolume
open KiwiLean.R189.StableFullCovolume KiwiLean.R189.SharpPeelScales
open KiwiLean.R189.SharpInitialization

namespace KiwiLean.R189.ReverseMinkowskiWidthBridge

/-- The norm-parameter gate of the stronger LRR-width Lean supplier. -/
theorem literal_parameter_admissible {r : ℕ} (rPositive : 0 < r) :
    0 < 10 * (Real.log (r : ℝ) + 2) ∧
      130 * Real.log ((r : ℝ) + 1) ≤ (10 * (Real.log (r : ℝ) + 2)) ^ 2 := by
  have rOne : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast rPositive
  have rPos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans_le rOne
  have logNonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg rOne
  have logTwoLe : Real.log 2 ≤ 1 := by
    have bound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at bound
    exact bound
  have logBound : Real.log ((r : ℝ) + 1) ≤ Real.log (r : ℝ) + 1 := by
    calc
      _ ≤ Real.log ((r : ℝ) * 2) := Real.log_le_log (by positivity) (by linarith only [rOne])
      _ = Real.log (r : ℝ) + Real.log 2 := Real.log_mul rPos.ne' (by norm_num)
      _ ≤ _ := add_le_add le_rfl logTwoLe
  refine ⟨by linarith only [logNonneg], ?_⟩
  nlinarith only [logBound, logNonneg, sq_nonneg (Real.log (r : ℝ))]

universe u

/-- The stronger actual Gaussian supplier, stated in the local
lattice vocabulary. This is a proposition, never an axiom. -/
def StrongerWidthSupplier : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L],
    0 < finrank ℝ F → AllSublatticeUnitCovolume L →
    ∀ t : ℝ, 0 < t → 130 * Real.log ((finrank ℝ F : ℝ) + 1) ≤ t ^ 2 →
      theta L (1 / t) 0 ≤ 3 / 2

/-- A proof at the stronger supplier's width yields exactly the
initialization interface for the literal Kiwi radius. -/
theorem unitSupplier_of_stronger_width (supplier : StrongerWidthSupplier.{u}) :
    UnitReverseMinkowski.{u} := by
  intro F _ _ _ L _ _ rank _ stable
  let r := finrank ℝ F
  have admissible := literal_parameter_admissible rank
  exact supplier F L rank stable (10 * (Real.log (r : ℝ) + 2)) admissible.1 admissible.2

end KiwiLean.R189.ReverseMinkowskiWidthBridge
