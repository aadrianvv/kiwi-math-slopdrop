import KiwiLean.S0003.Fluctuation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A standard Gumbel variable, obtained from a mean-one exponential variable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

namespace Gumbel
def law : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity fun t => ENNReal.ofReal (exp (-t))

def value (t : ℝ) := -log t

lemma mass (s : Set ℝ) (ms : MeasurableSet s) :
    law s = ENNReal.ofReal (∫ t in s ∩ Ioi (0:ℝ), exp (-t)) := by
  rw [law, withDensity_apply _ ms, Measure.restrict_restrict ms]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_neg_Ioi 0).mono_set inter_subset_right)
    (Eventually.of_forall fun _ => (exp_pos _).le)).symm

instance : IsProbabilityMeasure law := by
  constructor
  rw [mass _ MeasurableSet.univ, univ_inter, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

lemma positive : ∀ᵐ t ∂law, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma measurable : Measurable value := Real.measurable_log.neg

lemma cdf (x : ℝ) : law.real {t | value t ≤ x} = gumbelCDF x := by
  have E : {t | value t ≤ x} =ᵐ[law] Ici (exp (-x)) := by
    filter_upwards [positive] with t ht
    apply propext
    change -log t ≤ x ↔ exp (-x) ≤ t
    rw [← Real.le_log_iff_exp_le ht]
    constructor <;> intro h <;> linarith
  have h : Ici (exp (-x)) ⊆ Ioi (0:ℝ) := fun _ h => lt_of_lt_of_le (exp_pos _) h
  rw [Measure.real, measure_congr E, mass _ measurableSet_Ici, inter_eq_left.mpr h,
    integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi, ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

theorem expectation (f : ℝ → ℝ) :
    (∫ t, f t ∂law) = ∫ t in Ioi (0:ℝ), exp (-t) * f t := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

end Gumbel

end KiwiLean.S0003
