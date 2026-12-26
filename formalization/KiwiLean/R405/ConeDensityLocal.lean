import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace KiwiLean.R405
open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology
noncomputable section

/-- The actual singularity |t-c|^p is locally integrable on the real line,
including at c, whenever p > -1. -/
theorem cone_power_integrable {p a b c : ℝ} (hp : -1<p) :
    IntervalIntegrable (fun t : ℝ => |t-c|^p) volume a b := by
  have H (z : ℝ) (hz : 0≤z) : IntervalIntegrable (fun t : ℝ=>|t|^p) volume 0 z := by
    apply (intervalIntegrable_rpow' hp (a:=0) (b:=z)).congr_uIoo
    intro t ht
    rw [uIoo_of_le hz] at ht
    change t^p=|t|^p
    rw [abs_of_nonneg ht.1.le]
  have P (z : ℝ) : IntervalIntegrable (fun t : ℝ=>|t|^p) volume 0 z := by
    rcases le_total 0 z with hz|hz
    · exact H z hz
    · have h := (IntervalIntegrable.iff_comp_neg).mp (H (-z) (neg_nonneg.mpr hz))
      simpa only [neg_zero,neg_neg,abs_neg] using h
  have K : IntervalIntegrable (fun t : ℝ=>|t|^p) volume (a-c) (b-c) := (P (a-c)).symm.trans (P (b-c))
  simpa only [sub_add_cancel] using K.comp_sub_right c

/-- Local integrable cone bounds imply an actual integrable length density on
any compact parameter interval. No uniformity of the constants or exponents
is requested, and possible finite exceptional values are irrelevant. -/
theorem cone_density_integrable {ρ : ℝ→ℝ} {a b : ℝ}
    (hm : Measurable ρ)
    (hlocal : ∀ c ∈ Icc a b, ∃ ε B p : ℝ, 0<ε ∧ 0≤B ∧ -1<p ∧
      ∀ᵐ t ∂volume.restrict (Icc (c-ε) (c+ε)), ‖ρ t‖≤B*|t-c|^p) :
    IntegrableOn ρ (Icc a b) := by
  apply LocallyIntegrableOn.integrableOn_isCompact _ isCompact_Icc
  intro c hc
  obtain ⟨ε,B,p,hε,hB,hp,hbound⟩ := hlocal c hc
  refine ⟨Icc (c-ε) (c+ε), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  have hI : c-ε≤c+ε := by linarith
  have h := (cone_power_integrable (a:=c-ε) (b:=c+ε) (c:=c) hp).const_mul B
  have H := (intervalIntegrable_iff_integrableOn_Icc_of_le hI).mp h
  exact Integrable.mono' H hm.aestronglyMeasurable hbound

/-- A nonnegative cone density with one genuinely positive regular interval
has strictly positive length. -/
theorem cone_length_pos {ρ : ℝ→ℝ} (hI : IntegrableOn ρ (Icc 0 1))
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 1), 0≤ρ t)
    (hreg : ∃ a b : ℝ,0≤a ∧ a<b ∧ b≤1 ∧ ∀ t∈Ioo a b, 0<ρ t) :
    0 < ∫ t in (0:ℝ)..1, ρ t := by
  obtain ⟨a,b,ha,hab,hb,hpos⟩ := hreg
  have hJ : Ioo a b ⊆ Icc (0:ℝ) 1 := fun t ht=>⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
  have hS : Ioo a b ⊆ Function.support ρ := fun t ht=>ne_of_gt (hpos t ht)
  have H : 0 < (volume.restrict (Icc (0:ℝ) 1)) (Function.support ρ) := by
    apply lt_of_lt_of_le _ (measure_mono hS)
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hJ,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have L := (integral_pos_iff_support_of_nonneg_ae hn hI).mpr H
  rw [integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  exact L

#print axioms cone_power_integrable
#print axioms cone_density_integrable
#print axioms cone_length_pos
end
end KiwiLean.R405
