module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import KiwiLean.R189.WindingCentralReduction

@[expose] public section

/-!
# R189: the large-energy part of the central integral

For l>0.4h and 1≤y≤2, pay exp(-l/2) from the actual
width-√2σ Gaussian and take out the penalty
exp(-0.4h(1/y-1/2)). Equation (6) supplies its mass bound.

The source's exponent bracket can be bounded without a
differentiation step: log y≥1-1/y gives
-½ log y-0.4/y≤-0.4. Since log 2<0.7, the whole bracket
is at most -1/50. This gives an explicit high-energy integral
bound and an exact split from the still separate low-energy part.
-/

namespace KiwiLean.R189.WindingCentralHighEnergy

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.LatticeWindings KiwiLean.R189.GaussianMoment
open KiwiLean.R189.IntermediateScaleGaussian KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingCentralReduction

noncomputable section

local notation "loEdge" => (-1 : ℝ)
local notation "hiEdge" => (1 : ℝ)

/-- The source's large-energy bracket, with explicit negative rate. -/
theorem high_energy_bracket_le {y : ℝ} (yOne : 1 ≤ y) :
    -(Real.log y) / 2 - (2 / 5 : ℝ) * y⁻¹ + 1 / 5 + (51 / 200 : ℝ) * Real.log 2 ≤
      -(1 / 50 : ℝ) := by
  have yPositive := zero_lt_one.trans_le yOne
  have logLower := Real.one_sub_inv_le_log_of_pos yPositive
  have inverseLe : y⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one yOne
  linarith only [logLower, inverseLe, Real.log_two_lt_d9.le]

/-- A high energy term pays one width-√2σ summand and a common penalty. -/
theorem high_energy_term_le {a y l H : ℝ}
    (aOne : 1 ≤ a) (yPositive : 0 < y) (yTwo : y ≤ 2)
    (HNonnegative : 0 ≤ H) (large : (2 / 5 : ℝ) * H ≤ l) :
    Real.exp (-(a * l) / y) ≤ Real.exp (-l / 2) *
      Real.exp (-((2 / 5 : ℝ) * H * (y⁻¹ - 1 / 2))) := by
  have lNonnegative := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) HNonnegative).trans large
  have halfLe : (1 / 2 : ℝ) ≤ y⁻¹ := by
    rw [one_div]
    exact inv_anti₀ yPositive yTwo
  have rateNonneg := sub_nonneg.mpr halfLe
  have productLe : (2 / 5 : ℝ) * H * (y⁻¹ - 1 / 2) ≤ (y⁻¹ - 1 / 2) * l := by
    rw [mul_comm ((2 / 5 : ℝ) * H)]
    exact mul_le_mul_of_nonneg_left large rateNonneg
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -l / y := div_le_div_of_nonneg_right
      (neg_le_neg (by simpa only [one_mul] using mul_le_mul_of_nonneg_right aOne lNonnegative))
      yPositive.le
    _ = -l / 2 - (y⁻¹ - 1 / 2) * l := by ring
    _ ≤ _ := by simpa only [sub_eq_add_neg] using sub_le_sub_left productLe (-l / 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev HighEnergyPoint (L : Submodule ℤ E) (σ : ℝ) :=
  {z : L // (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ) < centralEnergy σ (z : E)}

abbrev LowEnergyPoint (L : Submodule ℤ E) (σ : ℝ) :=
  {z : L // centralEnergy σ (z : E) ≤ (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ)}

def centralEnergyTerm (σ u : ℝ) (z : E) : ℝ :=
  Real.exp (-(centralEnergyScale (Module.finrank ℝ E) * centralEnergy σ z) / centralY u)

def centralHighKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)

def centralLowKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∑' z : LowEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)

/-- Convergence at each u follows by comparison with the same Gaussian
written at its positive precision. -/
theorem centralEnergyTerm_summable (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (u : ℝ) :
    Summable fun z : L => centralEnergyTerm σ u (z : E) := by
  let a := centralEnergyScale (Module.finrank ℝ E)
  let y := centralY u
  let precision := (a * Real.pi) / (σ ^ 2 * y)
  have aPositive : 0 < a := Real.exp_pos _
  have yPositive : 0 < y := centralY_positive u
  have precisionPositive : 0 < precision :=
    div_pos (mul_pos aPositive Real.pi_pos) (mul_pos (pow_pos σPositive 2) yPositive)
  refine (summable_shifted_gaussian L precisionPositive (0 : E)).congr fun z => ?_
  change Real.exp (-precision * ‖(z : E) - 0‖ ^ 2) =
    Real.exp (-(a * (Real.pi * ‖(z : E)‖ ^ 2 / σ ^ 2)) / y)
  rw [sub_zero]
  congr 1
  dsimp only [precision]
  field_simp [σPositive.ne', yPositive.ne']

/-- The strict high-energy cutoff and its non-strict complement
partition the exact central kernel. -/
theorem centralKernel_split_low_high (L : Submodule ℤ E) [DiscreteTopology L] {σ : ℝ}
    (σPositive : 0 < σ) (u : ℝ) :
    centralKernel L σ u = centralLowKernel L σ u + centralHighKernel L σ u := by
  let low : Set L := {z | centralEnergy σ (z : E) ≤ (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ)}
  let reindex : ↥lowᶜ ≃ HighEnergyPoint L σ :=
    Equiv.subtypeEquivRight (fun z => by
      change ¬ centralEnergy σ (z : E) ≤ (2 / 5 : ℝ) * (Module.finrank ℝ E : ℝ) ↔ _
      exact not_le)
  have reindexSum :
      (∑' z : ↥lowᶜ, centralEnergyTerm σ u (z.1 : E)) =
        ∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E) :=
    reindex.tsum_eq (fun z : HighEnergyPoint L σ => centralEnergyTerm σ u (z.1 : E))
  have split := (centralEnergyTerm_summable L σPositive u).tsum_subtype_add_tsum_subtype_compl low
  rw [reindexSum] at split
  change
    (∑' z : LowEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)) +
      (∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)) =
        ∑' z : L, centralEnergyTerm σ u (z : E) at split
  let weight := centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2)
  change weight * (∑' z : L, centralEnergyTerm σ u (z : E)) =
    weight * (∑' z : LowEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)) +
      weight * (∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E))
  rw [← split, mul_add]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Width √2σ gives exactly exp(-l_z/2) term by term. -/
theorem energy_half_eq_gaussianWeight (σ : ℝ) (σPositive : 0 < σ) (z : E) :
    Real.exp (-centralEnergy σ z / 2) = gaussianWeight (Real.sqrt 2 * σ) z := by
  rw [centralEnergy, gaussianWeight, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [σPositive.ne']

private theorem first_grid_le_count {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    1 ≤ scaleCount σ := by
  have reciprocalTwo : (2 : ℝ) ≤ 1 / σ := (le_div_iff₀ P.sigmaPositive).mpr
    (by linarith only [P.sigma_half])
  have logTwoPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logLe := Real.log_le_log (by norm_num : (0 : ℝ) < 2) reciprocalTwo
  have ellOne : 1 ≤ Real.log (1 / σ) / Real.log 2 :=
    (le_div_iff₀ logTwoPositive).mpr (by simpa only [one_mul] using logLe)
  have countLe : 4 * (Real.log (1 / σ) / Real.log 2) ≤ (scaleCount σ : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (1 : ℝ) ≤ (scaleCount σ : ℝ) by linarith only [ellOne, countLe])

variable [MeasurableSpace E] [BorelSpace E]

/-- The literal j=1 instance of (6), in exponential form. -/
theorem theta_first_dyadic_exp_bound (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    theta L (Real.sqrt 2 * σ) 0 ≤
      20 * Real.exp ((51 / 200 : ℝ) * (Module.finrank ℝ E : ℝ) * Real.log 2) := by
  have rootWidth : dyadicWidth σ 1 = Real.sqrt 2 * σ := by
    change dyadicWidth σ (0 + 1) = _
    rw [dyadicWidth_succ]
    simp [dyadicWidth]
  have first := theta_intermediate_width_eq_six L P.sigmaPositive P.rankLarge P.sigmaRank
    covolumeLower massL massDual (first_grid_le_count P)
  rw [rootWidth] at first
  calc
    _ ≤ 20 * ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ ((51 / 100 : ℝ) * (Module.finrank ℝ E : ℝ)) :=
      by simpa only [Nat.cast_one] using first
    _ = _ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      congr 1
      ring

/-- The source's large-energy pointwise estimate with the explicit
exponential rate h/50. -/
theorem centralHighKernel_pointwise_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s u : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    (uBound : |u| ≤ 1) :
    centralHighKernel L σ u ≤ 20 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50) := by
  let H := (Module.finrank ℝ E : ℝ)
  let y := centralY u
  let a := centralEnergyScale (Module.finrank ℝ E)
  let penalty := (2 / 5 : ℝ) * H * (y⁻¹ - 1 / 2)
  let baseline (z : L) := Real.exp (-centralEnergy σ (z : E) / 2)
  have HNonnegative : 0 ≤ H := Nat.cast_nonneg _
  have yPositive : 0 < y := centralY_positive u
  have yOne : 1 ≤ y := le_add_of_nonneg_right (sq_nonneg _)
  have yTwo : y ≤ 2 := centralY_le_two uBound
  have aOne : 1 ≤ a := Real.one_le_exp_iff.mpr (div_nonneg (by norm_num) HNonnegative)
  have reduce (z : HighEnergyPoint L σ) :
      centralEnergyTerm σ u (z.1 : E) ≤ baseline z.1 * Real.exp (-penalty) :=
    high_energy_term_le aOne yPositive yTwo HNonnegative z.2.le
  have baselineSum : Summable baseline := by
    change Summable (fun z : L => Real.exp (-centralEnergy σ (z : E) / 2))
    simpa only [energy_half_eq_gaussianWeight σ P.sigmaPositive] using
      summable_gaussianWeight L (mul_pos (Real.sqrt_pos.2 (by norm_num)) P.sigmaPositive)
  have baseline_on_high : Summable (fun z : HighEnergyPoint L σ => baseline z.1) :=
    baselineSum.comp_injective Subtype.val_injective
  have highSum : Summable (fun z : HighEnergyPoint L σ => centralEnergyTerm σ u (z.1 : E)) :=
    (baseline_on_high.mul_right (Real.exp (-penalty))).of_nonneg_of_le
      (fun _ => Real.exp_nonneg _) reduce
  have fullBaseline : (∑' z : L, baseline z) = theta L (Real.sqrt 2 * σ) 0 := by
    change (∑' z : L, Real.exp (-centralEnergy σ (z : E) / 2)) = _
    simp only [energy_half_eq_gaussianWeight σ P.sigmaPositive, theta_eq_tsum_weight]
  have subBaseline : (∑' z : HighEnergyPoint L σ, baseline z.1) ≤ theta L (Real.sqrt 2 * σ) 0 :=
    (baselineSum.tsum_subtype_le _ {z : L | (2 / 5 : ℝ) * H < centralEnergy σ (z : E)}
      (fun _ => Real.exp_nonneg _)).trans_eq fullBaseline
  have sumBound : (∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)) ≤
      (20 * Real.exp ((51 / 200 : ℝ) * H * Real.log 2)) * Real.exp (-penalty) := by
    calc
      _ ≤ ∑' z : HighEnergyPoint L σ, baseline z.1 * Real.exp (-penalty) :=
        highSum.tsum_le_tsum reduce (baseline_on_high.mul_right _)
      _ = (∑' z : HighEnergyPoint L σ, baseline z.1) * Real.exp (-penalty) := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (subBaseline.trans (theta_first_dyadic_exp_bound L P covolumeLower massL massDual))
        (Real.exp_nonneg _)
  have exponentBound :
      Real.log y * (-H / 2) + ((51 / 200 : ℝ) * H * Real.log 2) - penalty ≤ -H / 50 := by
    calc
      _ = H * (-(Real.log y) / 2 - (2 / 5 : ℝ) * y⁻¹ + 1 / 5 +
          (51 / 200 : ℝ) * Real.log 2) := by dsimp only [penalty]; ring
      _ ≤ H * (-(1 / 50 : ℝ)) :=
        mul_le_mul_of_nonneg_left (high_energy_bracket_le yOne) HNonnegative
      _ = _ := by ring
  change y ^ (-H / 2) * (∑' z : HighEnergyPoint L σ, centralEnergyTerm σ u (z.1 : E)) ≤
    20 * Real.exp (-H / 50)
  calc
    _ ≤ y ^ (-H / 2) * ((20 * Real.exp ((51 / 200 : ℝ) * H * Real.log 2)) * Real.exp (-penalty)) :=
      mul_le_mul_of_nonneg_left sumBound (Real.rpow_nonneg yPositive.le _)
    _ = 20 * Real.exp (Real.log y * (-H / 2) + ((51 / 200 : ℝ) * H * Real.log 2) - penalty) := by
      rw [Real.rpow_def_of_pos yPositive, Real.exp_sub, Real.exp_add, Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentBound) (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centralHighKernel_nonneg (L : Submodule ℤ E) (σ u : ℝ) : 0 ≤ centralHighKernel L σ u :=
  mul_nonneg (Real.rpow_nonneg (centralY_positive u).le _) (tsum_nonneg fun _ => Real.exp_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem centralHighKernel_measurable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (σ : ℝ) : Measurable (centralHighKernel L σ) := by
  have yContinuous : Continuous centralY := by unfold centralY; fun_prop
  have weightContinuous :
      Continuous (fun u => centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
    yContinuous.rpow_const (fun u => Or.inl (centralY_positive u).ne')
  have termContinuous (z : HighEnergyPoint L σ) : Continuous (fun u => centralEnergyTerm σ u (z.1 : E)) := by
    unfold centralEnergyTerm
    exact Real.continuous_exp.comp (continuous_const.div yContinuous
      (fun u => (centralY_positive u).ne'))
  exact weightContinuous.measurable.mul (Measurable.tsum fun z => (termContinuous z).measurable)

/-- The true high-energy contribution to (12) before the leading
square root, with the length-two interval accounted for. -/
theorem centralHighKernel_integral_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    IntervalIntegrable (centralHighKernel L σ) volume loEdge hiEdge ∧
      (∫ u in loEdge..hiEdge, centralHighKernel L σ u) ≤
        40 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50) := by
  let C := 20 * Real.exp (-(Module.finrank ℝ E : ℝ) / 50)
  let I := Icc loEdge hiEdge
  have order : loEdge ≤ hiEdge := by norm_num
  have constantInt : IntegrableOn (fun _ : ℝ => C) I volume := continuous_const.integrableOn_Icc
  have hLe (u : ℝ) (hu : u ∈ I) : centralHighKernel L σ u ≤ C :=
    centralHighKernel_pointwise_le L P covolumeLower massL massDual (abs_le.mpr hu)
  have highInt : IntegrableOn (centralHighKernel L σ) I volume := by
    refine constantInt.mono' (centralHighKernel_measurable L σ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet I)] with u hu
    rw [Real.norm_of_nonneg (centralHighKernel_nonneg L σ u)]
    exact hLe u hu
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le order).mpr highInt, ?_⟩
  rw [intervalIntegral.integral_of_le order, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ _u in I, C := setIntegral_mono_on highInt constantInt measurableSet_Icc hLe
    _ = (2 : ℝ) * C := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le order]
      norm_num
    _ = _ := by dsimp only [C]; ring

end
end KiwiLean.R189.WindingCentralHighEnergy
