import KiwiLean.R189.SharpCentralWinding
import KiwiLean.R189.SharpFirstIntegral
import KiwiLean.R189.SharpSecondTail
import KiwiLean.R189.SharpSamplingNormalizer
import KiwiLean.R189.WindingContraction

/-!
# R189 small peels: the actual winding expectation contracts

The central and both outside pieces are integrals of the same winding
ratio; the measurable sets partition the unit interval exactly.
The central dual and common sampling corrections both fit well inside
the quantitative margin in SMALL-PEELS.md §1.4. This module does not
claim reverse Minkowski or the final existence of a rank-n basis.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingBandIntegral KiwiLean.R189.WindingMinimumScale
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingCentralReduction
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingContraction
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpCentralWinding
open KiwiLean.R189.SharpContractionBudget KiwiLean.R189.SharpFirstBands
open KiwiLean.R189.SharpFirstIntegral KiwiLean.R189.SharpSecondIntegral
open KiwiLean.R189.SharpSecondTail KiwiLean.R189.SharpSamplingNormalizer

namespace KiwiLean.R189.SharpWindingContraction

private theorem sharp_numeric_combined {H : ℝ} (rankLarge : 65536 ≤ H) :
    (1 + (1 / 1000 : ℝ) / H) *
      ((1 + 1 / (H + 2) ^ 2) * (sharpMain H + centralHighError H) +
        ((1 / 1000 : ℝ) / H + (1 / 1000 : ℝ) / H)) ≤ 2 - (1 / 100 : ℝ) / H := by
  let e := (1 / 1000 : ℝ) / H
  let d := 1 / (H + 2) ^ 2
  let c := e + d + e * d
  let q := (1 + e) * ((1 + d) * centralHighError H + (e + e))
  have hPos : 0 < H := by linarith
  have eNonneg : 0 ≤ e := by positivity
  have eOne : e ≤ 1 := (div_le_iff₀ hPos).mpr (by linarith)
  have dNonneg : 0 ≤ d := by positivity
  have dLe : d ≤ e := by
    calc
      _ ≤ 1 / H ^ 2 := div_le_div_of_nonneg_left zero_le_one (pow_pos hPos _)
        (pow_le_pow_left₀ hPos.le (by linarith) _)
      _ ≤ _ := (div_le_div_iff₀ (pow_pos hPos _) hPos).mpr (by
        nlinarith only [mul_nonneg hPos.le (show 0 ≤ H - 1000 by linarith)])
  have dOne : d ≤ 1 := dLe.trans eOne
  have cNonneg : 0 ≤ c := by dsimp only [c]; positivity
  have cLe : c ≤ (1 / 100 : ℝ) / H := by
    calc
      _ ≤ e + e + e :=
        add_le_add (add_le_add le_rfl dLe) (mul_le_of_le_one_right eNonneg dOne)
      _ = (3 / 1000 : ℝ) / H := by dsimp only [e]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hPos.le
  have hiNonneg : 0 ≤ centralHighError H := by unfold centralHighError peelRadius; positivity
  have hiLe : (1 + d) * centralHighError H ≤ 2 * e :=
    mul_le_mul (by linarith only [dOne]) (sharpCentralHighError_le rankLarge) hiNonneg (by norm_num)
  have qLe : q ≤ (1 / 100 : ℝ) / H := by
    calc
      _ ≤ 2 * (2 * e + (e + e)) :=
        mul_le_mul (by linarith only [eOne]) (add_le_add hiLe le_rfl)
          (by positivity) (by norm_num)
      _ = (8 / 1000 : ℝ) / H := by dsimp only [e]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hPos.le
  change (1 + e) * ((1 + d) * (sharpMain H + centralHighError H) + (e + e)) ≤ _
  calc
    _ = (1 + c) * sharpMain H + q := by dsimp only [c, q]; ring
    _ ≤ _ := sharpMain_with_errors (by linarith) cNonneg cLe qLe

/-- Closed first range and open second range partition the outside
interval, including the boundary X=Bσ exactly once. -/
theorem sharp_outside_partition (B s σ : ℝ) :
    Disjoint (firstOutsideWindow B s σ) (secondOutsideWindow B s σ) ∧
      outsideWindow B s = firstOutsideWindow B s σ ∪ secondOutsideWindow B s σ := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · intro τ a b
    exact (not_lt_of_ge (show minimumX B s τ ≤ B * σ from a.2))
      (show B * σ < minimumX B s τ from b.2)
  · ext τ
    constructor
    · intro outside
      rcases le_or_gt (minimumX B s τ) (B * σ) with first | second
      · exact Or.inl ⟨outside, first⟩
      · exact Or.inr ⟨outside, second⟩
    · rintro (first | second)
      · exact first.1
      · exact second.1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- True sharp contraction, with only the uniform numerical
second-range budget still a hypothesis (supplied eventually below). -/
theorem sharp_expectation_le_of_tail (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hLarge : 65536 ≤ Module.finrank ℝ E)
    {β σ B : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10)
    (σPositive : 0 < σ) (σCap : σ ≤ sharpCap β (Module.finrank ℝ E))
    (BLower : 4 * σ ^ (-1 - β) ≤ B) (BUpper : B ≤ 200 * σ ^ (-1 - β))
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    (secondBudget : 400 * peelRadius (Module.finrank ℝ E : ℝ) *
      ((32 : ℝ) ^ (Module.finrank ℝ E : ℝ) *
        σ ^ ((49 / 100 : ℝ) * β * (Module.finrank ℝ E : ℝ) - 2 - β)) ≤
      (1 / 1000 : ℝ) / (Module.finrank ℝ E : ℝ)) :
    windingExpectation L B (nextRadius (Module.finrank ℝ E) σ) ≤
      2 - (1 / 100 : ℝ) / (Module.finrank ℝ E : ℝ) := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  let s := nextRadius h σ
  let g := peelRadius H * (B / s)
  let f (τ : ℝ) := windingJointMass L B s τ / theta L B 0
  let e := (1 / 1000 : ℝ) / H
  let d := 1 / (H + 2) ^ 2
  have hSmall : 8192 ≤ h := (by norm_num : 8192 ≤ 65536).trans hLarge
  have hRealLarge : (65536 : ℝ) ≤ H := by
    change (65536 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hLarge
  have hPos : 0 < h := (by norm_num : 0 < 8192).trans_le hSmall
  let : Nontrivial L := nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℤ L by rw [ZLattice.rank ℝ L]; exact hPos)
  have P : CentralScales h σ B s := centralScales_of_sharp_inputs βPositive hSmall σPositive σCap BLower
  have sample := sharp_winding_expectation_prefactor_le L hSmall σPositive P.B_positive P.s_positive
    (by simpa only [mul_comm] using P.product_ge_four) massDual
  have central := sharpWinding_central_normalized_le L P detLower massL massDual
  have first := sharp_first_outside_normalized_le L hSmall βLe σPositive P.sigmaCap
    P.B_positive BUpper detLower massL massDual
  have second := (sharp_second_outside_normalized_le L hSmall βPositive.le βLe σPositive P.sigmaCap
    BLower BUpper detLower massL massDual).trans secondBudget
  have rNonneg : 0 ≤ s / B := div_nonneg P.s_positive.le P.B_positive.le
  have rightEnd : s / B ∈ centralWindow B s :=
    ⟨by linarith only [rNonneg], le_rfl⟩
  have half : s / B ≤ 1 / 2 := (P.window_subset rightEnd).2
  have unitIntegrable := winding_ratio_integrable_unit L P.B_positive P.s_positive
  have centerInt : IntegrableOn f (centralWindow B s) volume :=
    unitIntegrable.mono_set P.window_subset
  have outsideInt : IntegrableOn f (outsideWindow B s) volume :=
    unitIntegrable.mono_set (fun _ hτ => hτ.1)
  have firstInt : IntegrableOn f (firstOutsideWindow B s σ) volume :=
    outsideInt.mono_set (fun _ hτ => hτ.1)
  have secondInt : IntegrableOn f (secondOutsideWindow B s σ) volume :=
    outsideInt.mono_set (fun _ hτ => hτ.1)
  have centralPart := central_outside_partition (B := B) half
  have outsidePart := sharp_outside_partition B s σ
  have split :
      (∫ τ : ℝ in (-(1 / 2) : ℝ)..(1 / 2), f τ) =
        (∫ τ in centralWindow B s, f τ) +
          ((∫ τ in firstOutsideWindow B s σ, f τ) + ∫ τ in secondOutsideWindow B s σ, f τ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2),
      ← integral_Icc_eq_integral_Ioc, centralPart.2,
      setIntegral_union centralPart.1 (measurable_outsideWindow B s) centerInt outsideInt,
      outsidePart.2,
      setIntegral_union outsidePart.1 (measurable_secondOutsideWindow P.B_positive P.s_positive)
        firstInt secondInt]
  calc
    _ ≤ (1 + e) * (g * (∫ τ : ℝ in (-(1 / 2) : ℝ)..(1 / 2), f τ)) := sample
    _ = (1 + e) * (g * (∫ τ in centralWindow B s, f τ) +
        (g * (∫ τ in firstOutsideWindow B s σ, f τ) + g * (∫ τ in secondOutsideWindow B s σ, f τ))) := by
      rw [split, mul_add g, mul_add g]
    _ ≤ (1 + e) * ((1 + d) * (sharpMain H + centralHighError H) + (e + e)) :=
      mul_le_mul_of_nonneg_left (add_le_add central (add_le_add first second)) (by positivity)
    _ ≤ _ := sharp_numeric_combined hRealLarge

/-- A common eventual rank for the whole analytic peel. The numerical
tail and the tiny-shell requirement both hold uniformly in σ. -/
theorem exists_sharp_analytic_rank {β : ℝ} (βPositive : 0 < β) :
    ∃ h₀ : ℕ, 65536 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      (2 + β ≤ β * (h : ℝ)) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ sharpCap β h →
        400 * peelRadius (h : ℝ) * ((32 : ℝ) ^ (h : ℝ) *
          σ ^ ((49 / 100 : ℝ) * β * (h : ℝ) - 2 - β)) ≤ (1 / 1000 : ℝ) / (h : ℝ) := by
  obtain ⟨h₂, _, tail⟩ := exists_second_range_tail_rank βPositive
  let j := Nat.ceil ((2 + β) / β)
  let h₀ := max 65536 (max h₂ j)
  refine ⟨h₀, le_max_left _ _, ?_⟩
  intro h hAbove
  have jLe : j ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hAbove
  have twoLe : h₂ ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hAbove
  have rankBudget : (2 + β) / β ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast jLe)
  refine ⟨?_, tail h twoLe⟩
  exact ((div_le_iff₀ βPositive).mp rankBudget).trans_eq (mul_comm _ _)

end KiwiLean.R189.SharpWindingContraction
