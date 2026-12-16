import KiwiLean.R192.SigmaFinitePoissonLaplace
import KiwiLean.R192.StableGammaLaplace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R192 §§1 and 4: existence of the actual positive stable scalar law

The intensity is the literal Gamma-normalized power density on the
positive half-line. The sigma-finite finite-piece construction gives
its Laplace functional. The zero-parameter limit proves the actual
sum finite almost surely; the infinite-parameter limit rules out a
zero atom. No abstract stable distribution or Poisson exponent is
postulated.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

namespace KiwiLean.R192.PositiveStableLaw

open SigmaFinitePoissonLaplace

/-- The Gamma-normalized stable jump intensity on the positive half-line. -/
noncomputable def jumpMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t =>
    ENNReal.ofReal ((α / Real.Gamma (1 - α)) * t ^ (-1 - α)))

instance (α : ℝ) : SigmaFinite (jumpMeasure α) := by
  unfold jumpMeasure
  infer_instance

/-- The harmless extension of the mark observable off the support
of the positive jump measure. -/
def mark (t : ℝ) : ℝ := max 0 t

theorem mark_nonneg (t : ℝ) : 0 ≤ mark t := le_max_left _ _

theorem measurable_mark : Measurable mark := measurable_const.max measurable_id

private theorem density_aemeasurable (α : ℝ) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal ((α / Real.Gamma (1 - α)) * t ^ (-1 - α)))
      (volume.restrict (Ioi 0)) :=
  ((continuousOn_id.rpow_const (fun _ ht => Or.inl (ne_of_gt (show 0 < _ from ht)))).const_mul _)
    |>.aestronglyMeasurable measurableSet_Ioi |>.aemeasurable.ennreal_ofReal

private theorem weighted_decrement_ae {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    (fun t : ℝ => (ENNReal.ofReal ((α / Real.Gamma (1 - α)) * t ^ (-1 - α))).toReal •
      (1 - Real.exp (-(b * mark t)))) =ᵐ[volume.restrict (Ioi 0)]
      fun t => (α / Real.Gamma (1 - α)) * StableGammaLaplace.kernel α b t := by
  have positiveGamma := Real.Gamma_pos_of_pos (sub_pos.mpr hα₁)
  filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have tNonneg : 0 ≤ t := le_of_lt ht
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hα.le positiveGamma.le)
      (Real.rpow_nonneg tNonneg _)), smul_eq_mul, mark, max_eq_right tNonneg, StableGammaLaplace.kernel]
  ring

theorem integrable_decrement {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    Integrable (fun t => 1 - Real.exp (-(b * mark t))) (jumpMeasure α) := by
  unfold jumpMeasure
  apply (integrable_withDensity_iff_integrable_smul₀' (density_aemeasurable α)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  exact (integrable_congr (weighted_decrement_ae (b := b) hα hα₁)).mpr
    ((StableGammaLaplace.integrableOn_kernel hα hα₁ hb).const_mul (α / Real.Gamma (1 - α)))

theorem integral_decrement {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    (∫ t, 1 - Real.exp (-(b * mark t)) ∂jumpMeasure α) = b ^ α := by
  unfold jumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (density_aemeasurable α)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    integral_congr_ae (weighted_decrement_ae hα hα₁), integral_const_mul]
  exact StableGammaLaplace.normalized_laplace hα hα₁ hb

/-- Evaluate the sum of all positive jump sizes, expressed first in
ENNReal so that the pointwise definition is measurable everywhere.
Finiteness for the actual probability law is proved below. -/
noncomputable def stableSample (η : Cloud ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (stratumSum mark n η)).toReal

theorem measurable_stableSample : Measurable stableSample := by
  unfold stableSample
  apply ENNReal.measurable_toReal.comp
  conv =>
    enter [1,η]
    rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup (fun n => Finset.measurable_sum (Finset.range n) fun i _ =>
    (measurable_stratumSum measurable_mark i).ennreal_ofReal)

private theorem scalar_piece_laplace {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    (∫ η, CountableLaplaceAssembly.expNegSum (fun n => b * stratumSum mark n η)
      ∂cloudLaw (jumpMeasure α)) = Real.exp (-(b ^ α)) := by
  have scale (n : ℕ) (η : Cloud ℝ) :
      stratumSum (fun t => b * mark t) n η = b * stratumSum mark n η := by
    unfold stratumSum FiniteMarkedPoisson.markedSum
    exact (Finset.mul_sum _ _ _).symm
  simpa only [scale, integral_decrement hα hα₁ hb] using
    laplace_cloud (jumpMeasure α) (measurable_mark.const_mul b) (fun t => mul_nonneg hb (mark_nonneg t))
      (integrable_decrement hα hα₁ hb)

theorem summable_jumps_ae {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ η ∂cloudLaw (jumpMeasure α), Summable (fun n => stratumSum mark n η) :=
  CountableLaplaceAssembly.summable_ae_of_stable_laplace hα
    (measurable_stratumSum measurable_mark) (stratumSum_nonneg mark_nonneg)
    (fun _ hb => scalar_piece_laplace hα hα₁ hb.le)

theorem stableSample_laplace {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    (∫ η, Real.exp (-(b * stableSample η)) ∂cloudLaw (jumpMeasure α)) = Real.exp (-(b ^ α)) := by
  rw [← scalar_piece_laplace hα hα₁ hb]
  apply integral_congr_ae
  filter_upwards [summable_jumps_ae hα hα₁] with η sum
  have posTerms (n : ℕ) : 0 ≤ stratumSum mark n η := stratumSum_nonneg mark_nonneg n η
  have realSum : stableSample η = ∑' n, stratumSum mark n η := by
    rw [stableSample, ← ENNReal.ofReal_tsum_of_nonneg posTerms sum,
      ENNReal.toReal_ofReal (tsum_nonneg posTerms)]
  classical
  rw [realSum, CountableLaplaceAssembly.expNegSum, ite_eq_left (sum.mul_left b), tsum_mul_left]

/-- An atom at zero would contribute the same positive lower bound
to every Laplace transform. The stable transform tends to zero. -/
theorem stableSample_positive_ae {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ η ∂cloudLaw (jumpMeasure α), 0 < stableSample η := by
  let P := cloudLaw (jumpMeasure α)
  let zeros : Set (Cloud ℝ) := {η | stableSample η = 0}
  have measurableZeros : MeasurableSet zeros := measurable_stableSample (measurableSet_singleton 0)
  have massLE (n : ℕ) : P.real zeros ≤ Real.exp (-((n : ℝ) ^ α)) := by
    have weightMeas : Measurable (fun η => Real.exp (-((n : ℝ) * stableSample η))) :=
      Real.measurable_exp.comp (measurable_stableSample.const_mul (n : ℝ)).neg
    have finiteWeight : Integrable (fun η => Real.exp (-((n : ℝ) * stableSample η))) P :=
      (integrable_const (1 : ℝ)).mono' weightMeas.aestronglyMeasurable (ae_of_all _ fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
    rw [← integral_indicator_one (μ := P) measurableZeros,
      ← stableSample_laplace hα hα₁ (Nat.cast_nonneg n)]
    refine integral_mono_ae ((integrable_const 1).indicator measurableZeros) finiteWeight
      (ae_of_all _ fun η => ?_)
    by_cases h : η ∈ zeros
    · have eq : stableSample η = 0 := h
      simp only [Pi.one_apply, Set.indicator_of_mem h, eq, mul_zero, neg_zero, Real.exp_zero, le_refl]
    · rw [Set.indicator_of_notMem h]
      exact (Real.exp_pos _).le
  have tendsZero : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ α))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have massReal : P.real zeros = 0 :=
    le_antisymm (ge_of_tendsto' tendsZero massLE) measureReal_nonneg
  have mass : P zeros = 0 :=
    ((ENNReal.toReal_eq_zero_iff (P zeros)).mp massReal).resolve_right (measure_ne_top _ _)
  have nonzero : ∀ᵐ η ∂P, stableSample η ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using mass
  filter_upwards [nonzero] with η hnz
  exact lt_of_le_of_ne ENNReal.toReal_nonneg hnz.symm

/-- Actual probability law obtained by mapping the constructed
cloud into the measurable real jump sum. -/
noncomputable def stableLaw (α : ℝ) : Measure ℝ :=
  (cloudLaw (jumpMeasure α)).map stableSample

instance (α : ℝ) : IsProbabilityMeasure (stableLaw α) :=
  ⟨by rw [stableLaw, Measure.map_apply measurable_stableSample MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem stableLaw_positive {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ t ∂stableLaw α, 0 < t :=
  (ae_map_iff measurable_stableSample.aemeasurable measurableSet_Ioi).mpr
    (stableSample_positive_ae hα hα₁)

theorem stableLaw_laplace {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    (∫ t, Real.exp (-(b * t)) ∂stableLaw α) = Real.exp (-(b ^ α)) := by
  have weight : Measurable (fun t : ℝ => Real.exp (-(b * t))) :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg :
      Measurable (fun t : ℝ => -(b * t)))
  rw [stableLaw, integral_map measurable_stableSample.aemeasurable weight.aestronglyMeasurable]
  exact stableSample_laplace hα hα₁ hb

end KiwiLean.R192.PositiveStableLaw
