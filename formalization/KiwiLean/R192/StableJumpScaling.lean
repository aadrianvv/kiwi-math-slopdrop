import KiwiLean.R192.PositiveStableLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# R192 §1: intensity normalization behind (2)

Multiplying the jump sizes by `r>0` changes the exact power
intensity by `r^α`. This gives the pooled intensity and the exact
first/second rates of the finite Poisson split. It does not by
itself identify the conditional marks of an arbitrary pooled cloud.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.StableJumpScaling

open PositiveStableLaw FinitePoissonSplit

private theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : X → ℝ≥0∞) :
    Measure.map e (μ.withDensity f) = (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply f (e.measurable hs),
    withDensity_apply _ hs, e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map]
  simp only [MeasurableEquiv.symm_apply_apply]

private noncomputable def density (α t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((α / Real.Gamma (1 - α)) * t ^ (-1 - α))

private theorem measurable_density (α : ℝ) : Measurable (density α) :=
  (measurable_const.mul (measurable_id.pow_const (-1 - α))).ennreal_ofReal

private theorem density_scale (α : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ENNReal.ofReal r⁻¹ * density α (r⁻¹ * t) = ENNReal.ofReal (r ^ α) * density α t := by
  have factor : r⁻¹ * (r⁻¹) ^ (-1 - α) = r ^ α := by
    calc
      _ = r ^ (-1 : ℝ) * r ^ (-(-1 - α)) := by
        rw [Real.rpow_neg_one, Real.rpow_neg hr.le, Real.inv_rpow hr.le]
      _ = r ^ ((-1 : ℝ) + (-(-1 - α))) := (Real.rpow_add hr _ _).symm
      _ = r ^ α := by congr 1; ring
  unfold density
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α)]
  congr 1
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) ht, ← factor]
  ring

/-- Exact measure change of variables for the Gamma-normalized
positive jump intensity. -/
theorem map_jumpMeasure_mul (α : ℝ) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun t : ℝ => r * t) (jumpMeasure α) = ENNReal.ofReal (r ^ α) • jumpMeasure α := by
  let e := MeasurableEquiv.mulLeft₀ r hr.ne'
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have preimage : e ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    change 0 < r * t ↔ 0 < t
    exact mul_pos_iff_of_pos_left hr
  have base : Measure.map e μ = ENNReal.ofReal r⁻¹ • μ := by
    change Measure.map e (volume.restrict (Ioi 0)) = _
    rw [← preimage, ← e.measurableEmbedding.restrict_map,
      MeasurableEquiv.coe_mulLeft₀ hr.ne', Real.map_volume_mul_left hr.ne',
      abs_of_pos (inv_pos.mpr hr), Measure.restrict_smul]
  change Measure.map e (μ.withDensity (density α)) = ENNReal.ofReal (r ^ α) • μ.withDensity (density α)
  rw [map_density e, base]
  ext s hs
  have pullMeas : Measurable (fun t => density α (e.symm t)) :=
    (measurable_density α).comp e.symm.measurable
  rw [withDensity_apply _ hs, Measure.smul_apply, withDensity_apply _ hs,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ pullMeas, ← lintegral_const_mul _ (measurable_density α)]
  apply lintegral_congr_ae
  have supported : ∀ᵐ t ∂μ.restrict s, t ∈ Ioi (0 : ℝ) :=
    ae_restrict_of_ae (self_mem_ae_restrict measurableSet_Ioi)
  filter_upwards [supported] with t ht
  change ENNReal.ofReal r⁻¹ * density α (r⁻¹ * t) = ENNReal.ofReal (r ^ α) * density α t
  exact density_scale α hr ht.le

/-- Keep the direction coordinate unchanged in the same exact
intensity scaling. -/
theorem map_markedIntensity_mul {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (α : ℝ) {r : ℝ} (hr : 0 < r) :
    Measure.map (Prod.map (fun t : ℝ => r * t) id) ((jumpMeasure α).prod ν) =
      ENNReal.ofReal (r ^ α) • (jumpMeasure α).prod ν := by
  have scaleMeas : Measurable (fun t : ℝ => r * t) := measurable_const.mul measurable_id
  rw [← Measure.map_prod_map _ _ scaleMeas measurable_id,
    Measure.map_id, map_jumpMeasure_mul α hr, Measure.prod_smul_left]

theorem pooled_markedIntensity {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (jumpMeasure α).prod ν +
      Measure.map (Prod.map (fun t : ℝ => r * t) id) ((jumpMeasure α).prod ν) =
      (1 + ENNReal.ofReal (r ^ α)) • (jumpMeasure α).prod ν := by
  rw [map_markedIntensity_mul ν α hr, add_smul, one_smul]

/-- The normalized first color probability for a split into intensity
ratios one and `q`. In (2), `q = r^α` by the measure computation. -/
noncomputable def firstProb (q : ℝ≥0) : I :=
  ⟨(1 + (q : ℝ))⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right q.2)⟩⟩

/-- On a finite piece the actual law of both counts is a product,
with the two exact normalized rates. -/
theorem split_pooled_counts (base q : ℝ≥0) :
    splitCounts ((1 + q) * base) (firstProb q) =
      (poissonMeasure base).prod (poissonMeasure (q * base)) := by
  have positive : 0 < 1 + (q : ℝ) := by positivity
  have fir : firstRate ((1 + q) * base) (firstProb q) = base := by
    apply NNReal.eq
    change (1 + (q : ℝ)) * (base : ℝ) * (1 + (q : ℝ))⁻¹ = base
    field_simp
  have sec : secondRate ((1 + q) * base) (firstProb q) = q * base := by
    apply NNReal.eq
    change (1 + (q : ℝ)) * (base : ℝ) * (1 - (1 + (q : ℝ))⁻¹) = (q : ℝ) * base
    field_simp
    ring
  rw [splitCounts_eq_independent_poisson, fir, sec]

/-- Probability in equation (2), as an actual Mathlib unit-interval
parameter for the finite count split. -/
noncomputable def stableFirstProb (α r : ℝ) : I :=
  firstProb (Real.toNNReal (r ^ α))

theorem stableFirstProb_real (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (stableFirstProb α r : ℝ) = 1 / (1 + r ^ α) := by
  change (1 + (Real.toNNReal (r ^ α) : ℝ))⁻¹ = _
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hr.le α), one_div]

theorem split_scaled_pooled_counts (base : ℝ≥0) (α r : ℝ) :
    splitCounts ((1 + Real.toNNReal (r ^ α)) * base) (stableFirstProb α r) =
      (poissonMeasure base).prod (poissonMeasure (Real.toNNReal (r ^ α) * base)) :=
  split_pooled_counts _ _

end KiwiLean.R192.StableJumpScaling
