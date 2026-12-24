import KiwiLean.R189.SharpDyadicGrid
import KiwiLean.R189.SharpCentralLowMass
import KiwiLean.R189.SharpContractionBudget

/-!
# R189 small peels: the complete central primal kernel

SMALL-PEELS.md §1.4, lines 203–239. The high spectrum pays the
actual Gaussian mass at √2σ and the bracket ≤−1/50; the low spectrum
uses the same heat scale e^(4/H) and the exact nonzero discount.
No dual prefactor or off-central bound is presumed here.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingCentralReduction KiwiLean.R189.LatticeWindings
open KiwiLean.R189.WindingCentralHighEnergy KiwiLean.R189.SharpDyadicGrid
open KiwiLean.R189.SharpCentralScore KiwiLean.R189.SharpCentralLowMass
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.SharpContractionBudget

namespace KiwiLean.R189.SharpCentralPrimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def sharpCentralTerm (σ u : ℝ) (z : E) : ℝ :=
  tiltedKernel (Module.finrank ℝ E : ℝ)
    (Real.exp (4 / (Module.finrank ℝ E : ℝ)) * centralEnergy σ z) u

def sharpCentralKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  ∑' z : L, sharpCentralTerm σ u (z : E)

def sharpCentralHighKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  ∑' z : HighEnergyPoint L σ, sharpCentralTerm σ u (z.1 : E)

theorem sharpCentralTerm_summable (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) (u : ℝ) :
    Summable fun z : L => sharpCentralTerm σ u (z : E) := by
  let H := (Module.finrank ℝ E : ℝ)
  let A := Real.exp (4 / H)
  let y := centralY u
  let p := (A * Real.pi) / (σ ^ 2 * y)
  have yPos : 0 < y := centralY_positive u
  have pPos : 0 < p := by
    dsimp only [p]
    exact div_pos (mul_pos (Real.exp_pos _) Real.pi_pos) (mul_pos (pow_pos σPositive _) yPos)
  refine ((summable_shifted_gaussian L pPos (0 : E)).mul_left (y ^ (-H / 2))).congr fun z => ?_
  change y ^ (-H / 2) * Real.exp (-p * ‖(z : E) - 0‖ ^ 2) =
    y ^ (-H / 2) * Real.exp (-(A * centralEnergy σ (z : E)) / y)
  rw [sub_zero]
  congr 2
  dsimp only [centralEnergy, p]
  field_simp [σPositive.ne', yPos.ne']

/-- The exact primal kernel is partitioned by the source's complementary
energy inequalities l≤0.4H and l>0.4H. -/
theorem sharpCentralKernel_split (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) (u : ℝ) :
    sharpCentralKernel L σ u = sharpCentralLowKernel L σ u + sharpCentralHighKernel L σ u := by
  let lower : Set L :=
    {z | centralEnergy σ (z : E) ≤ (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ)}
  let reindex : ↥lowerᶜ ≃ HighEnergyPoint L σ :=
    Equiv.subtypeEquivRight (fun z => by
      change ¬ centralEnergy σ (z : E) ≤ (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ) ↔ _
      exact not_le)
  have hi :
      (∑' z : ↥lowerᶜ, sharpCentralTerm σ u (z.1 : E)) =
        ∑' z : HighEnergyPoint L σ, sharpCentralTerm σ u (z.1 : E) :=
    reindex.tsum_eq (fun z : HighEnergyPoint L σ => sharpCentralTerm σ u (z.1 : E))
  have split := (sharpCentralTerm_summable L σPositive u).tsum_subtype_add_tsum_subtype_compl lower
  rw [hi] at split
  exact split.symm

theorem sharpCentralHigh_pointwise_le (L : Submodule ℤ E) [DiscreteTopology L]
    {σ u : ℝ} (σPositive : 0 < σ) (uBound : |u| ≤ 1)
    (firstGrid : theta L (Real.sqrt 2 * σ) 0 ≤
      20 * Real.exp ((51 / 200 : ℝ) * (Module.finrank ℝ E : ℝ) * Real.log 2)) :
    sharpCentralHighKernel L σ u ≤ 20 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50) := by
  let H := (Module.finrank ℝ E : ℝ)
  let y := centralY u
  let A := Real.exp (4 / H)
  let price := (2 / 5 : ℝ) * H * (y⁻¹ - 1 / 2)
  let w := fun z : L => gaussianWeight (Real.sqrt 2 * σ) (z : E)
  let k := y ^ (-H / 2) * Real.exp (-price)
  have hNonneg : 0 ≤ H := Nat.cast_nonneg _
  have yPos : 0 < y := centralY_positive u
  have yOne : 1 ≤ y := le_add_of_nonneg_right (sq_nonneg _)
  have yTwo : y ≤ 2 := centralY_le_two uBound
  have aOne : 1 ≤ A := Real.one_le_exp_iff.mpr (div_nonneg (by norm_num) hNonneg)
  have kNonneg : 0 ≤ k := mul_nonneg (Real.rpow_nonneg yPos.le _) (Real.exp_nonneg _)
  have perTerm (z : HighEnergyPoint L σ) : sharpCentralTerm σ u (z.1 : E) ≤ w z.1 * k := by
    have reduction := high_energy_term_le aOne yPos yTwo hNonneg z.2.le
    rw [energy_half_eq_gaussianWeight σ σPositive] at reduction
    change y ^ (-H / 2) * Real.exp (-(A * centralEnergy σ (z.1 : E)) / y) ≤ _
    exact (mul_le_mul_of_nonneg_left reduction (Real.rpow_nonneg yPos.le _)).trans_eq (by
      dsimp only [w, k]
      ring)
  have weightSum : Summable w :=
    summable_gaussianWeight L (mul_pos (Real.sqrt_pos.2 (by norm_num)) σPositive)
  have hiSum := (sharpCentralTerm_summable L σPositive u).comp_injective
    (Subtype.val_injective (p := fun z : L => (2 / 5 : ℝ) * H < centralEnergy σ (z : E)))
  have hiWeights := weightSum.comp_injective
    (Subtype.val_injective (p := fun z : L => (2 / 5 : ℝ) * H < centralEnergy σ (z : E)))
  have remaining : (∑' z : HighEnergyPoint L σ, w z.1) ≤ theta L (Real.sqrt 2 * σ) 0 := by
    rw [theta_eq_tsum_weight]
    exact weightSum.tsum_subtype_le _ {z : L | (2 / 5 : ℝ) * H < centralEnergy σ (z : E)}
      (fun _ => Real.exp_nonneg _)
  have logBudget :
      (51 / 200 : ℝ) * H * Real.log 2 + Real.log y * (-H / 2) - price ≤ -H / 50 := by
    calc
      _ = H * (-(Real.log y) / 2 - (2 / 5 : ℝ) * y⁻¹ + 1 / 5 +
          (51 / 200 : ℝ) * Real.log 2) := by dsimp only [price]; ring
      _ ≤ H * (-(1 / 50 : ℝ)) :=
        mul_le_mul_of_nonneg_left (high_energy_bracket_le yOne) hNonneg
      _ = _ := by ring
  calc
    _ ≤ ∑' z : HighEnergyPoint L σ, w z.1 * k := hiSum.tsum_le_tsum perTerm (hiWeights.mul_right _)
    _ = (∑' z : HighEnergyPoint L σ, w z.1) * k := tsum_mul_right
    _ ≤ (20 * Real.exp ((51 / 200 : ℝ) * H * Real.log 2)) * k :=
      mul_le_mul_of_nonneg_right (remaining.trans firstGrid) kNonneg
    _ = 20 * Real.exp ((51 / 200 : ℝ) * H * Real.log 2 + Real.log y * (-H / 2) - price) := by
      dsimp only [k]
      rw [Real.rpow_def_of_pos yPos, Real.exp_sub, Real.exp_add, Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr logBudget) (by norm_num)

theorem sharpCentralHigh_integral_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ)
    (firstGrid : theta L (Real.sqrt 2 * σ) 0 ≤
      20 * Real.exp ((51 / 200 : ℝ) * (Module.finrank ℝ E : ℝ) * Real.log 2)) :
    IntervalIntegrable (sharpCentralHighKernel L σ) volume (-1) 1 ∧
      (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralHighKernel L σ u) ≤
        40 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50) := by
  let C := 20 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50)
  let I := Icc (-1 : ℝ) 1
  have order : (-1 : ℝ) ≤ 1 := by norm_num
  have constantInt : IntegrableOn (fun _ : ℝ => C) I volume := continuous_const.integrableOn_Icc
  have kernelMeas : Measurable (sharpCentralHighKernel L σ) :=
    Measurable.tsum (fun z : HighEnergyPoint L σ => (tiltedKernel_continuous _ _).measurable)
  have kernelNonneg (u : ℝ) : 0 ≤ sharpCentralHighKernel L σ u :=
    tsum_nonneg fun z => by unfold sharpCentralTerm tiltedKernel; positivity
  have point (u : ℝ) (hu : u ∈ I) : sharpCentralHighKernel L σ u ≤ C :=
    sharpCentralHigh_pointwise_le L σPositive (abs_le.mpr hu) firstGrid
  have integrable : IntegrableOn (sharpCentralHighKernel L σ) I volume := by
    refine constantInt.mono' kernelMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet I)] with u hu
    rw [Real.norm_of_nonneg (kernelNonneg u)]
    exact point u hu
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le order).mpr integrable, ?_⟩
  rw [intervalIntegral.integral_of_le order, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ _u in I, C := setIntegral_mono_on integrable constantInt measurableSet_Icc point
    _ = (2 : ℝ) * C := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le order]
      norm_num
    _ = _ := by dsimp only [C]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The full primal expression in (204), with no stand-in for the
actual lattice Gaussian shifted width or for the high spectrum. -/
theorem sharpCentral_integral_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (hLarge : 8192 ≤ Module.finrank ℝ E)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    IntervalIntegrable (sharpCentralKernel L σ) volume (-1) 1 ∧
      peelRadius (Module.finrank ℝ E : ℝ) *
          (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralKernel L σ u) ≤
        sharpMain (Module.finrank ℝ E : ℝ) + centralHighError (Module.finrank ℝ E : ℝ) := by
  have lo := sharpCentralLow_integral_le L σPositive hLarge massL
  have hi := sharpCentralHigh_integral_le L σPositive
    (theta_first_grid_le L σPositive σCap covolumeLower massL massDual)
  have split := funext (sharpCentralKernel_split L σPositive)
  rw [split]
  refine ⟨lo.1.add hi.1, ?_⟩
  rw [intervalIntegral.integral_add lo.1 hi.1, mul_add]
  exact add_le_add lo.2 (mul_le_mul_of_nonneg_left hi.2 (Real.sqrt_nonneg _))

end KiwiLean.R189.SharpCentralPrimal
