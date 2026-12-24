import KiwiLean.R189.WindingContractionArithmetic
import KiwiLean.R189.WindingCentralErrors
import KiwiLean.R189.WindingCentralLowEnergy
import KiwiLean.R189.WindingOutsideIntegral

/-!
# The actual winding expectation is strictly below 2−1/h

This combines the exact bound underlying (10), the central and outside
decomposition, the finite scalar error budget, and the inverse-norm
sampling normalization (8). It does not assert the separate shell
concentration estimate or a projected lattice with small mass.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingNormalizer KiwiLean.R189.WindingCentralErrors
open KiwiLean.R189.WindingCentralReduction KiwiLean.R189.WindingBandIntegral
open KiwiLean.R189.WindingCentralLowEnergy KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingOutsideIntegral KiwiLean.R189.WindingContractionArithmetic

namespace KiwiLean.R189.WindingContraction

local notation "lowEnd" => (-(1 / 2) : ℝ)
local notation "highEnd" => (1 / 2 : ℝ)

theorem centralWindow_membership (B s τ : ℝ) :
    τ ∈ centralWindow B s ↔ |τ| ≤ s / B := abs_le.symm

/-- Inclusive central and strictly outside regions give an exact partition
of the unit integration window. -/
theorem central_outside_partition {B s : ℝ} (half : s / B ≤ highEnd) :
    Disjoint (centralWindow B s) (outsideWindow B s) ∧
      Icc lowEnd highEnd = centralWindow B s ∪ outsideWindow B s := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · intro τ central outside
    exact (not_lt_of_ge ((centralWindow_membership B s τ).mp central)) outside.2
  · ext τ
    rw [Set.mem_union, centralWindow_membership]
    change τ ∈ Icc lowEnd highEnd ↔
      |τ| ≤ s / B ∨ (τ ∈ Icc lowEnd highEnd ∧ s / B < |τ|)
    constructor
    · intro unit
      rcases le_or_gt |τ| (s / B) with inside | outside
      · exact Or.inl inside
      · exact Or.inr ⟨unit, outside⟩
    · rintro (inside | ⟨unit, -⟩)
      · exact abs_le.mp (inside.trans half)
      · exact unit

theorem centralWindow_half {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    s / B ≤ highEnd := by
  have σOne : σ ≤ 1 := by linarith only [P.sigma_half]
  have BOne : 1 ≤ B := ((le_div_iff₀ (pow_pos P.sigmaPositive 5)).mpr
    (by simpa only [one_mul] using (pow_le_one₀ P.sigmaPositive.le σOne : σ ^ 5 ≤ 1))).trans P.BLower
  exact (div_le_self P.s_positive.le BOne).trans (P.s_le_sigma.trans P.sigma_half)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact sampling coefficient used in the outside integral. The
central correction already bounds the reciprocal of the sampling loss
because the extra dual error is nonnegative. -/
theorem normalizedSamplingPrefactor_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    (theta L B 0) / (s * sampleNormalizer L B) ≤
      peelCorrection (Module.finrank ℝ E) * (peelRadius (Module.finrank ℝ E : ℝ) * (B / s)) := by
  let h := Module.finrank ℝ E
  let Z := theta L B 0
  let W := sampleNormalizer L B
  let r := peelRadius (h : ℝ)
  let q := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
  have ZOne : 1 < Z := one_lt_theta_of_nontrivial L P.B_positive
  have ZPositive : 0 < Z := zero_lt_one.trans ZOne
  have rPositive : 0 < r := Real.sqrt_pos.mpr (div_pos P.rank_real_positive Real.two_pi_pos)
  have qPositive : 0 < q := Real.rpow_pos_of_pos
    (sub_pos.mpr ((div_lt_iff₀ ZPositive).mpr (by simpa only [one_mul] using ZOne))) _
  have lossBound : q⁻¹ ≤ peelCorrection h := by
    have δNonnegative : 0 ≤ centralDualError σ B := Real.rpow_nonneg (by norm_num) _
    calc
      _ = 1 / q := (one_div _).symm
      _ ≤ (1 + centralDualError σ B) / q :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right δNonnegative) qPositive.le
      _ ≤ _ := central_correction_le_explicit L P massDual
  have lowerW : Z / (B * r) * q ≤ W := sampleNormalizer_lower_bound_eq_eight L P.B_positive
  change Z / (s * W) ≤ peelCorrection h * (r * (B / s))
  calc
    _ ≤ Z / (s * (Z / (B * r) * q)) :=
      div_le_div_of_nonneg_left ZPositive.le
        (mul_pos P.s_positive (mul_pos (div_pos ZPositive (mul_pos P.B_positive rPositive)) qPositive))
        (mul_le_mul_of_nonneg_left lowerW P.s_positive.le)
    _ = q⁻¹ * (r * (B / s)) := by
      field_simp [ZPositive.ne', P.s_positive.ne', P.B_positive.ne', rPositive.ne', qPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right lossBound
      (mul_nonneg rPositive.le (div_nonneg P.B_positive.le P.s_positive.le))

variable [MeasurableSpace E] [BorelSpace E]

/-- The strict expected-value contraction of the genuine R189
inverse-norm law. No shell-probability input is used. -/
theorem windingExpectation_lt_two_sub_rank_inv (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    windingExpectation L B s < 2 - 1 / (Module.finrank ℝ E : ℝ) := by
  have hPositive : 0 < Module.finrank ℝ E := (by decide : 0 < 8192).trans_le P.rankLarge
  have : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPositive)
  let h := Module.finrank ℝ E
  let Z := theta L B 0
  let W := sampleNormalizer L B
  let r := peelRadius (h : ℝ)
  let prefactor := Z / (s * W)
  let f : ℝ → ℝ := fun τ => windingJointMass L B s τ / Z
  have ZPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L P.B_positive)
  have fNonnegative (τ : ℝ) : 0 ≤ f τ :=
    div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) ZPositive.le
  have radiusNonnegative : 0 ≤ r := Real.sqrt_nonneg _
  have correctionNonnegative : 0 ≤ peelCorrection h := by unfold peelCorrection; positivity
  have fUnit : IntegrableOn f (Icc lowEnd highEnd) volume :=
    winding_ratio_integrable_unit L P.B_positive P.s_positive
  have half := centralWindow_half P
  have partition := central_outside_partition (B := B) (s := s) half
  have fCentral : IntegrableOn f (centralWindow B s) volume := fUnit.mono_set fun τ hτ =>
    abs_le.mp (((centralWindow_membership B s τ).mp hτ).trans half)
  have fOutside : IntegrableOn f (outsideWindow B s) volume := fUnit.mono_set fun _ hτ => hτ.1
  have splitInt :
      (∫ τ in lowEnd..highEnd, f τ) =
        (∫ τ in centralWindow B s, f τ) + ∫ τ in outsideWindow B s, f τ := by
    rw [intervalIntegral.integral_of_le (by norm_num : lowEnd ≤ highEnd),
      ← integral_Icc_eq_integral_Ioc, partition.2,
      setIntegral_union partition.1 (measurable_outsideWindow B s) fCentral fOutside]
  have center : prefactor * (∫ τ in centralWindow B s, f τ) ≤
      peelCorrection h * (centralMain (h : ℝ) + centralHighError (h : ℝ)) := by
    have correction := central_sampling_contribution_explicit L P massDual
    have central := centralKernel_integral_bound L P covolumeLower massL massDual
    exact correction.trans (mul_le_mul_of_nonneg_left central correctionNonnegative)
  have outside : prefactor * (∫ τ in outsideWindow B s, f τ) ≤
      peelCorrection h * outsideBudget h σ B s := by
    have outsideNonnegative : 0 ≤ ∫ τ in outsideWindow B s, f τ := integral_nonneg fNonnegative
    have coefficient : prefactor ≤ peelCorrection h * (r * (B / s)) :=
      normalizedSamplingPrefactor_le L P massDual
    calc
      _ ≤ (peelCorrection h * (r * (B / s))) * (∫ τ in outsideWindow B s, f τ) :=
        mul_le_mul_of_nonneg_right coefficient outsideNonnegative
      _ ≤ (peelCorrection h * (r * (B / s))) *
          (40 * σ ^ h + 2880 * (s / B) * outsideDecay h) :=
        mul_le_mul_of_nonneg_left (integral_winding_ratio_outside_le L P covolumeLower massL massDual)
          (mul_nonneg correctionNonnegative
            (mul_nonneg radiusNonnegative (div_nonneg P.B_positive.le P.s_positive.le)))
      _ = _ := by unfold outsideBudget outsideDecay r; ring
  have normalized : windingExpectation L B s ≤ prefactor * (∫ τ in lowEnd..highEnd, f τ) :=
    (windingExpectation_normalized_le L P.B_positive P.s_positive).2
  calc
    _ ≤ _ := normalized
    _ = prefactor * (∫ τ in centralWindow B s, f τ) +
          prefactor * (∫ τ in outsideWindow B s, f τ) := by rw [splitInt, mul_add]
    _ ≤ _ := add_le_add center outside
    _ < _ := expectation_budget_lt P.rankLarge P.sigmaPositive P.sigmaRank
      P.B_positive P.s_positive P.B_div_s_le

end KiwiLean.R189.WindingContraction
