module

public import KiwiLean.Wave44_5Support.Wave44_5Functional
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Inverse

@[expose] public section

open scoped BigOperators Topology NNReal ENNReal
open Filter Set
namespace KiwiLean.Wave44_5

noncomputable def initialSeries (q : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (coefficient q)

theorem wordSeries_eq_formal_sum (q : ℕ) :
    wordSeries q = (initialSeries q).sum := by
  funext z
  exact (FormalMultilinearSeries.ofScalars_sum_eq (coefficient q) z).symm

theorem wordSeries_analytic (q : ℕ) (hq : 0 < q) (z : ℂ)
    (hz : (q:ℝ)*‖z‖ < 1) : AnalyticAt ℂ (wordSeries q) z := by
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  let r : ℝ≥0 := ⟨(q:ℝ)⁻¹, by positivity⟩
  have hR : (r:ℝ≥0∞) ≤ (initialSeries q).radius := by
    apply (initialSeries q).le_radius_of_bound 1
    intro n
    rw [initialSeries,FormalMultilinearSeries.ofScalars_norm]
    have H := norm_coefficient_le q n
    calc
      _ ≤ (q:ℝ)^n * (r:ℝ)^n := mul_le_mul_of_nonneg_right H (by positivity)
      _ = 1 := by
        change (q:ℝ)^n * ((q:ℝ)⁻¹)^n = 1
        rw [← mul_pow,mul_inv_cancel₀ hqp.ne',one_pow]
  have hZ : ‖z‖ < (r:ℝ) := by
    change ‖z‖ < (q:ℝ)⁻¹
    rw [← one_div,lt_div_iff₀ hqp,mul_comm]
    exact hz
  have hE : z ∈ Metric.eball (0:ℂ) (initialSeries q).radius := by
    apply mem_eball_zero_iff.mpr
    exact (enorm_lt_coe.mpr hZ).trans_le hR
  have hpos : 0 < (initialSeries q).radius := by
    exact lt_of_le_of_lt (by positivity : 0 ≤ ‖z‖ₑ) (mem_eball_zero_iff.mp hE)
  rw [wordSeries_eq_formal_sum]
  exact ((initialSeries q).hasFPowerSeriesOnBall hpos).analyticAt_of_mem hE

theorem value_at_special_point (q : ℕ) (hq : 2 ≤ q) :
    wordSeries q (((q:ℂ)⁻¹)^2) = (↑(∑' i, borderMass q i):ℂ) := by
  let z : ℂ := ((q:ℂ)⁻¹)^2
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqp : (0:ℝ) < q := by linarith
  have hZ : (q:ℝ)*‖z‖ < 1 := by
    change (q:ℝ)*‖((q:ℂ)⁻¹)^2‖ < 1
    rw [norm_pow,norm_inv,Complex.norm_natCast,pow_two]
    have H := inv_lt_one_of_one_lt₀ hq'
    calc
      _ = (q:ℝ)⁻¹ := by field_simp
      _ < _ := H
  have H := (wordSeries_summable q z hZ).tsum_eq_zero_add
  change wordSeries q z = _ at H
  have h0 : coefficient q 0 * z^0 = 0 := by simp [coefficient]
  rw [h0,zero_add] at H
  rw [H,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp [coefficient,borderMass,z,inv_pow,← pow_mul,div_eq_mul_inv]

theorem root_numerator_ne_zero (q : ℕ) (hq : 2 ≤ q) :
    1 - wordSeries q (((q:ℂ)⁻¹)^2) ≠ 0 := by
  rw [value_at_special_point q hq]
  intro H
  have HR := congrArg Complex.re H
  simp at HR
  linarith [pole_numerator_nonzero_at_root q hq]

#print axioms wordSeries_analytic
#print axioms root_numerator_ne_zero
end KiwiLean.Wave44_5
