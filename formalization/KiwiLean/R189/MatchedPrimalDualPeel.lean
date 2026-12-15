import KiwiLean.R189.MatchedZeroLayer
import KiwiLean.R189.SecondPeelScales

/-!
# The actual matched primal/dual pair (R189 §3)

At the coarse first width σ⁻⁷, use the already checked primal peel.
Its intrinsic dual is a genuine lattice of determinant a_v / D.
The separately proved second-width arithmetic feeds the actual
second dual peel, whose intrinsic dual is the zero-layer lattice.
This combines the source invariant without dilating the residual.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShell
open KiwiLean.R189.IntrinsicProjection KiwiLean.R189.IntrinsicCovolume
open KiwiLean.R189.MatchedZeroLayer KiwiLean.R189.SecondPeelScales

namespace KiwiLean.R189.MatchedPrimalDualPeel

def firstWidth (σ : ℝ) : ℝ := 1 / σ ^ 7

def scaleAfterOne (h : ℕ) (σ : ℝ) : ℝ := σ * Real.exp (-(100 / (h : ℝ)))

def scaleAfterTwo (h : ℕ) (σ : ℝ) : ℝ := scaleAfterOne (h - 1) (scaleAfterOne h σ)

/-- The literal initial choice in the coarse matched step lies in
the allowed interval for the primal peel. -/
theorem first_input_scales {h : ℕ} {σ : ℝ} (hLarge : 8192 ≤ h)
    (σPositive : 0 < σ) (σRank : σ ≤ 1 / (h : ℝ)) :
    PeelScales h σ (firstWidth σ) (scaleAfterOne h σ) := by
  have hOne : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast ((by decide : 1 ≤ 8192).trans hLarge)
  have hPos : 0 < (h : ℝ) := zero_lt_one.trans_le hOne
  have σOne : σ ≤ 1 :=
    σRank.trans ((div_le_iff₀ hPos).mpr (by simpa only [one_mul] using hOne))
  have square : σ ^ 2 ≤ 1 := pow_le_one₀ σPositive.le σOne
  have seven_le_five : σ ^ 7 ≤ σ ^ 5 := by
    rw [show (7 : ℕ) = 5 + 2 by decide, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg σPositive.le _) square
  have nine_le_seven : σ ^ 9 ≤ σ ^ 7 := by
    rw [show (9 : ℕ) = 7 + 2 by decide, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg σPositive.le _) square
  refine ⟨hLarge, σPositive, σRank, ?_, ?_, rfl⟩
  · exact div_le_div_of_nonneg_left zero_le_one (pow_pos σPositive 7) seven_le_five
  · exact div_le_div_of_nonneg_left zero_le_one (pow_pos σPositive 9) nine_le_seven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One genuine matched pair from the R189 recursive geometric invariant.
The residual lattice lives inside the actual intrinsic zero layer of
the primal projection, at dimension h−2 and the stated twice reduced
scale. No bounded-rank termination, basis induction, or exponent is
concluded by this theorem. -/
theorem exists_matched_pair (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (hLarge : 8194 ≤ Module.finrank ℝ E) (σPositive : 0 < σ)
    (σRank : σ ≤ 1 / (Module.finrank ℝ E : ℝ))
    (detLower : (1 / 2 : ℝ) ≤ ZLattice.covolume L volume)
    (detUpper : ZLattice.covolume L volume ≤ 2)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    let h := Module.finrank ℝ E
    let D := ZLattice.covolume L volume
    ∃ v ∈ goodShell L (firstWidth σ), SaturatedLine L v.1 ∧
      let plane := realNormalPlane (v.1 : E)
      let next := intrinsicProject L (v.1 : E)
      let _ : MeasurableSpace plane := borel plane
      let _ : BorelSpace plane := ⟨rfl⟩
      ∃ w ∈ goodShell (integralDual next) (secondWidth h ‖(v.1 : E)‖ D),
        SaturatedLine (integralDual next) w.1 ∧
          let residualPlane := realNormalPlane (w.1 : plane)
          let residual := intrinsicZeroLayer next (w.1 : plane)
          let _ : MeasurableSpace residualPlane := borel residualPlane
          let _ : BorelSpace residualPlane := ⟨rfl⟩
          Module.finrank ℝ residualPlane = h - 2 ∧
            DiscreteTopology residual ∧ Submodule.span ℝ (residual : Set residualPlane) = ⊤ ∧
            0 < scaleAfterTwo h σ ∧ scaleAfterTwo h σ ≤ 1 / (Module.finrank ℝ residualPlane : ℝ) ∧
            theta residual (scaleAfterTwo h σ) 0 ≤ 2 ∧
            theta (integralDual residual) (scaleAfterTwo h σ) 0 < 2 ∧
            ZLattice.covolume residual volume = D * ‖(w.1 : plane)‖ / ‖(v.1 : E)‖ ∧
            (1 / 2 : ℝ) ≤ ZLattice.covolume residual volume ∧ ZLattice.covolume residual volume ≤ 2 := by
  intro h D
  let B := firstWidth σ
  let s := scaleAfterOne h σ
  let t := scaleAfterTwo h σ
  have hLarge' : 8194 ≤ h := hLarge
  have P : PeelScales h σ B s :=
    first_input_scales (by omega) σPositive σRank
  have needCov : (1 / 10 : ℝ) ≤ D := (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2).trans detLower
  obtain ⟨v, vShell, vPrimitive, firstRank, firstDiscrete, firstSpan, firstMass, firstDualMass, firstCov⟩ :=
    exists_intrinsic_peel_with_covolume L P needCov massL massDual
  let plane := realNormalPlane (v.1 : E)
  let next := intrinsicProject L (v.1 : E)
  let : MeasurableSpace plane := borel plane
  let : BorelSpace plane := ⟨rfl⟩
  let : DiscreteTopology next := firstDiscrete
  let : IsZLattice ℝ next := ⟨firstSpan⟩
  let a := ‖(v.1 : E)‖
  let B₂ := secondWidth h a D
  change shellRadius h B / 2 ≤ a ∧ a ≤ 2 * shellRadius h B at vShell
  have vLo : shellRadius h B / 2 ≤ a := vShell.1
  have vHi : a ≤ 2 * shellRadius h B := vShell.2
  have covInverse : (ZLattice.covolume next volume)⁻¹ = a / D := by
    rw [show ZLattice.covolume next volume = D / a from firstCov, inv_div]
  have P₂ : PeelScales (Module.finrank ℝ plane) s B₂ t := by
    rw [show Module.finrank ℝ plane = h - 1 from firstRank]
    exact second_input_scales P (by omega) rfl detLower detUpper vLo vHi
  have secondCenter : shellRadius (Module.finrank ℝ plane) B₂ =
      (ZLattice.covolume next volume)⁻¹ := by
    rw [show Module.finrank ℝ plane = h - 1 from firstRank, covInverse]
    exact second_shellRadius_eq (by omega) a D
  have secondCovLower : (1 / 10 : ℝ) ≤ (ZLattice.covolume next volume)⁻¹ := by
    rw [covInverse]
    exact second_covolume_lower P rfl detLower detUpper vLo
  obtain ⟨w, wShell, wPrimitive, secondRank, secondDiscrete, secondSpan,
    secondMass, secondDualMass, secondCov, restoredLower, restoredUpper⟩ :=
    exists_second_dual_peel next P₂ secondCovLower secondCenter firstMass.le firstDualMass
  let residualPlane := realNormalPlane (w.1 : plane)
  let residual := intrinsicZeroLayer next (w.1 : plane)
  let : MeasurableSpace residualPlane := borel residualPlane
  let : BorelSpace residualPlane := ⟨rfl⟩
  have residualRank : Module.finrank ℝ residualPlane = h - 2 := by
    rw [show Module.finrank ℝ residualPlane = Module.finrank ℝ plane - 1 from secondRank,
      show Module.finrank ℝ plane = h - 1 from firstRank]
    omega
  have residualRankPositive : (0 : ℝ) < (Module.finrank ℝ residualPlane : ℝ) := by
    rw [residualRank]
    exact_mod_cast (show 0 < h - 2 by omega)
  have residualRankLe : (Module.finrank ℝ residualPlane : ℝ) ≤ (Module.finrank ℝ plane : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ residualPlane ≤ Module.finrank ℝ plane by
      rw [residualRank, show Module.finrank ℝ plane = h - 1 from firstRank]
      omega)
  have finalScale : t ≤ 1 / (Module.finrank ℝ residualPlane : ℝ) :=
    P₂.s_le_sigma.trans (P₂.sigmaRank.trans
      (div_le_div_of_nonneg_left zero_le_one residualRankPositive residualRankLe))
  have finalCov : ZLattice.covolume residual volume = D * ‖(w.1 : plane)‖ / a := by
    rw [show ZLattice.covolume residual volume =
        ZLattice.covolume next volume * ‖(w.1 : plane)‖ from secondCov,
      show ZLattice.covolume next volume = D / a from firstCov]
    ring
  exact ⟨v, vShell, vPrimitive, w, wShell, wPrimitive, residualRank, secondDiscrete, secondSpan,
    P₂.s_positive, finalScale, secondMass, secondDualMass, finalCov, restoredLower, restoredUpper⟩

end KiwiLean.R189.MatchedPrimalDualPeel
