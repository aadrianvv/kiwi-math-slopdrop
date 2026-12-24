import KiwiLean.P4b.GridPersistence
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp

/-! The finite-dimensional comparison passes to the exact stationary
persistence exponents with the full time-dilation gain. -/
namespace KiwiLean.P4b
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}
    {X : Ω → ℝ → ℝ} {Y : Ξ → ℝ → ℝ} {T q u a b : ℝ}

def HasRate (X : Ω → ℝ → ℝ) (μ : Measure Ω) (a : ℝ) : Prop :=
  (∀ᶠ T in atTop, 0 < survival X μ T) ∧
  Tendsto (fun T ↦ -Real.log (survival X μ T) / T) atTop (𝓝 a)

theorem survival_speed (Y : Ξ → ℝ → ℝ) (ν : Measure Ξ) (T : ℝ) (hu : 0 < u) :
    survival (fun ω t ↦ Y ω (u*t)) ν T = survival Y ν (u*T) := by
  unfold survival
  congr 1
  ext ω
  constructor
  · intro h t ht
    simpa only [mul_div_cancel₀ _ hu.ne'] using
      h (t/u) ⟨div_nonneg ht.1 hu.le, (div_le_iff₀ hu).mpr (ht.2.trans_eq (mul_comm _ _))⟩
  exact fun h t ht ↦ h (u*t) ⟨mul_nonneg hu.le ht.1, mul_le_mul_of_nonneg_left ht.2 hu.le⟩

theorem rate_comparison (hu : 0 < u) (ha : HasRate X μ a) (hb : HasRate Y ν b)
    (h : ∀ᶠ T in atTop, survival X μ T ≤ (survival Y ν (u*T))^q) :
    q * u * b ≤ a := by
  have ht : Tendsto (fun t ↦ u*t) atTop atTop := tendsto_id.const_mul_atTop hu
  refine le_of_tendsto_of_tendsto (((hb.2.comp ht).const_mul (q*u))) ha.2 ?_
  filter_upwards [h, ha.1, ht.eventually hb.1, eventually_gt_atTop (0:ℝ)] with t h₁ h₂ h₃ ht'
  change 0 < survival Y ν (u*t) at h₃
  have hh := Real.log_le_log h₂ h₁
  rw [Real.log_rpow h₃] at hh
  change q * u * (-Real.log (survival Y ν (u*t)) / (u*t)) ≤ -Real.log (survival X μ t) / t
  exact (show q * u * (-Real.log (survival Y ν (u*t)) / (u*t)) =
    -(q * Real.log (survival Y ν (u*t))) / t by field_simp).trans_le
    (div_le_div_of_nonneg_right (neg_le_neg hh) ht'.le)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Equations (7)–(9) after the two finite-dimensional inequalities
(Slepian and Gaussian perturbation) have been combined on each finite grid. -/
theorem rate_of_grid (hu : 0 < u) (hq : 0 ≤ q)
    (hm : ∀ t, Measurable fun ω ↦ X ω t) (hc : ∀ᵐ ω ∂μ, Continuous (X ω))
    (hm' : ∀ t, Measurable fun ω ↦ Y ω t) (hc' : ∀ᵐ ω ∂ν, Continuous (Y ω))
    (ha : HasRate X μ a) (hb : HasRate Y ν b)
    (h : ∀ s : Finset ℝ, (∀ t ∈ s, 0 ≤ t) →
      gridProb X μ s ≤ (gridProb (fun ω t ↦ Y ω (u*t)) ν s)^q) :
    q * u * b ≤ a := by
  refine rate_comparison hu ha hb ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [← survival_speed Y ν T hu]
  refine survival_le_of_grid hT hq hm hc (fun t ↦ hm' (u*t)) ?_
    (fun s hs ↦ h s fun t ht ↦ (hs t ht).1)
  filter_upwards [hc'] with ω hw
  exact hw.comp (continuous_const.mul continuous_id)

#print axioms rate_comparison
#print axioms rate_of_grid
end
end KiwiLean.P4b
