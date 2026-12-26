import KiwiLean.R007.ExactQuarterOrthant
import Mathlib.MeasureTheory.Integral.Layercake

/-! On any fixed upper orthant, exponential weighting can be integrated
over a bounded interval of ordinary slope thresholds. The original
Gibbs price at the lowest threshold dominates the whole integral. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

theorem measurable_low_orthant (r s d : ℝ) : MeasurableSet (lowOrthant r s d) := by
  apply IsClosed.measurableSet
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const (continuous_snd.fst.add continuous_snd.snd)).inter
      (isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd)))

theorem slope_damping_ge {t : ℝ} (tp : 0 < t) (tu : t ≤ 1) (x : ℝ) :
    t ≤ slopeDamping x ↔ 32 * log t ≤ x := by
  rw [slopeDamping,← log_le_iff_le_exp tp,le_div_iff₀ (by norm_num : (0:ℝ) < 32),le_min_iff]
  have nn := log_nonpos tp.le tu
  exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

def rawOrthant (θ : ℝ) (n : ℕ) (r s d : ℝ) : ℝ :=
  (temperature n)^θ * (pairLaw (originalTilt n) (quarterSide (temperature n))).real
    (quarterTriple n ⁻¹' lowOrthant r s d)

theorem weighted_orthant_layer (θ : ℝ) (n : ℕ) (r s d : ℝ) :
    (weightedQuarterLaw θ n).toMeasure.real (lowOrthant r s d) =
      ∫ t in Ioc (0:ℝ) 1, rawOrthant θ n (max r (32 * log t)) s d := by
  let μ := pairLaw (originalTilt n) (quarterSide (temperature n))
  let C := quarterTriple n ⁻¹' lowOrthant r s d
  let f := fun u => slopeDamping (quarterTriple n u).1
  let a := (temperature n)^θ
  have ap : 0 < a := rpow_pos_of_pos (temperature_pos n) _
  have fm : Measurable f := measurable_of_countable _
  have lo : ∀ u, 0 ≤ f u := fun u => (slopeDamping_pos _).le
  have hi : ∀ u, f u ≤ 1 := fun u => slopeDamping_le_one _
  have fi : Integrable f (μ.restrict C) := Integrable.of_bound fm.aestronglyMeasurable 1
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (lo u)]; exact hi u)
  have layer := fi.integral_eq_integral_Ioc_meas_le (M := 1) (ae_of_all _ lo) (ae_of_all _ hi)
  have changeLaw : (weightedQuarterLaw θ n).toMeasure.real (lowOrthant r s d) =
      a * ∫ u, f u ∂μ.restrict C := by
    rw [measureReal_def, weightedQuarterLaw, FiniteMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) (measurable_low_orthant ..)]
    change ((μ.withDensity (quarterDensity θ n)) C).toReal = _
    rw [withDensity_apply _ (Set.to_countable C).measurableSet,← integral_const_mul]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => mul_nonneg ap.le (lo u))
      (measurable_const.mul fm).aestronglyMeasurable).symm
  rw [changeLaw,layer,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have E : {u | t ≤ f u} ∩ C = quarterTriple n ⁻¹' lowOrthant (max r (32 * log t)) s d := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, f, slope_damping_ge ht.1 ht.2, C,
      mem_preimage, lowOrthant, max_le_iff]
    tauto
  change a * (μ.restrict C).real {u | t ≤ f u} = _
  rw [measureReal_restrict_apply (Set.to_countable {u | t ≤ f u}).measurableSet,E]
  rfl

#print axioms weighted_orthant_layer
end KiwiLean.R007.BlockFourier.MacroBridge
