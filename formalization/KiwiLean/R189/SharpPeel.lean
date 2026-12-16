import KiwiLean.R189.SharpWindingContraction
import KiwiLean.R189.SharpPeelSelection

/-!
# R189 small peels: literal local sharp peeling theorem

This closes SMALL-PEELS.md §1, with a threshold depending only on β.
Every stated local analytic premise is the actual mass, width, rank
or covolume premise of the source. The next lattice lives in the
intrinsic orthogonal plane. No initialization or global iteration
is claimed here.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingShell KiwiLean.R189.LatticeWindings
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpSecondRange
open KiwiLean.R189.SharpCentralWinding KiwiLean.R189.SharpWindingContraction
open KiwiLean.R189.SharpShellCore KiwiLean.R189.SharpPeelSelection

namespace KiwiLean.R189.SharpPeel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact local peel from its two deterministic eventual arithmetic
bounds. This form makes the rank-threshold quantifiers transparent. -/
theorem sharp_peel_of_analytic_budgets (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hLarge : 65536 ≤ Module.finrank ℝ E)
    {β σ B : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10)
    (σPositive : 0 < σ) (σCap : σ ≤ sharpCap β (Module.finrank ℝ E))
    (BLower : 4 * σ ^ (-1 - β) ≤ B) (BUpper : B ≤ 200 * σ ^ (-1 - β))
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    (shellBudget : 2 + β ≤ β * (Module.finrank ℝ E : ℝ))
    (secondBudget : 400 * KiwiLean.R189.WindingContractionArithmetic.peelRadius (Module.finrank ℝ E : ℝ) *
      ((32 : ℝ) ^ (Module.finrank ℝ E : ℝ) *
        σ ^ ((49 / 100 : ℝ) * β * (Module.finrank ℝ E : ℝ) - 2 - β)) ≤
      (1 / 1000 : ℝ) / (Module.finrank ℝ E : ℝ)) :
    let s := nextRadius (Module.finrank ℝ E) σ
    ∃ v ∈ goodShell L B, windingIndex L (v.1 : E) = 1 ∧ SaturatedLine L v.1 ∧
      theta (intrinsicProject L (v.1 : E)) s 0 < 2 ∧
      theta (integralDual (intrinsicProject L (v.1 : E))) s 0 ≤ 2 := by
  intro s
  have hSmall : 8192 ≤ Module.finrank ℝ E := (by norm_num : 8192 ≤ 65536).trans hLarge
  have P : CentralScales (Module.finrank ℝ E) σ B s :=
    centralScales_of_sharp_inputs βPositive hSmall σPositive σCap BLower
  have S : ShellScales (Module.finrank ℝ E) σ B :=
    ⟨hSmall, σPositive, P.B_positive, by simpa only [mul_comm] using P.product_ge_four⟩
  have actual := sharp_expectation_le_of_tail L hLarge βPositive βLe σPositive σCap
    BLower BUpper detLower massL massDual secondBudget
  exact sharp_peel_of_expectation_le L S (P.sigmaCap.trans (by norm_num)) shellBudget
    BUpper (sharp_width_product_lower σPositive BLower) P.s_positive P.s_le_sigma
    massL massDual actual

/-- The literal source local theorem: a single rank threshold works
across all lattices and all admissible σ, however small. -/
theorem exists_sharp_one_peel_rank (β : ℝ) (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ h₀ : ℕ, 65536 ≤ h₀ ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        [MeasurableSpace F] [BorelSpace F]
        (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L],
        h₀ ≤ Module.finrank ℝ F →
        ∀ {σ B : ℝ}, 0 < σ → σ ≤ sharpCap β (Module.finrank ℝ F) →
          4 * σ ^ (-1 - β) ≤ B → B ≤ 200 * σ ^ (-1 - β) →
          (1 / 10 : ℝ) ≤ ZLattice.covolume L →
          theta L σ 0 ≤ 2 → theta (integralDual L) σ 0 ≤ 2 →
          let s := nextRadius (Module.finrank ℝ F) σ
          ∃ v ∈ goodShell L B, windingIndex L (v.1 : F) = 1 ∧ SaturatedLine L v.1 ∧
            theta (intrinsicProject L (v.1 : F)) s 0 < 2 ∧
            theta (integralDual (intrinsicProject L (v.1 : F))) s 0 ≤ 2 := by
  obtain ⟨h₀, minRank, rankBudget⟩ := exists_sharp_analytic_rank βPositive
  refine ⟨h₀, minRank, ?_⟩
  intro F _ _ _ _ _ L _ _ rank σ B σPositive σCap BLower BUpper detLower massL massDual
  have budget := rankBudget (Module.finrank ℝ F) rank
  exact sharp_peel_of_analytic_budgets L (minRank.trans rank) βPositive βLe σPositive σCap
    BLower BUpper detLower massL massDual budget.1 (budget.2 σ σPositive σCap)

end KiwiLean.R189.SharpPeel
