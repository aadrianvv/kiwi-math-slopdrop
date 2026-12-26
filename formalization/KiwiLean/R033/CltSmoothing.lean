import KiwiLean.R033.CltReplacement
import KiwiLean.P4a.ScalarConcentration
import Mathlib.Probability.CDF
/-! Passage from smooth Lindeberg tests to an explicit Kolmogorov bound
against the standard Gaussian. No estimate on the mass of intervals under
the original coefficient law is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
def smoothedCDF (ν:Measure ℝ) (r y:ℝ):ℝ:=∫z,smoothStep ((y-z)/r) ∂ν
theorem smoothCDF_sandwich (ν:Measure ℝ) [IsProbabilityMeasure ν] {r:ℝ} (hr:0<r) (y:ℝ):
    cdf ν (y-3*r)≤smoothedCDF ν r y ∧ smoothedCDF ν r y≤cdf ν y:=by
  let f:=fun z:ℝ=>smoothStep ((y-z)/r)
  have im:Integrable f ν:=Integrable.mono' (integrable_const 1)
    (smoothStep_continuous.comp ((continuous_const.sub continuous_id).div_const r)).aestronglyMeasurable
    (ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (smoothStep_bounds _).1];exact (smoothStep_bounds _).2))
  have eq(a:ℝ):cdf ν a = ∫z,(Iic a).indicator (fun _:ℝ=>(1:ℝ)) z ∂ν:=by
    rw [cdf_eq_real,integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_one]
  constructor
  · rw [eq]
    apply integral_mono ((integrable_const _).indicator measurableSet_Iic) im
    intro z
    by_cases hz:z≤y-3*r
    · rw [indicator_of_mem (show z∈Iic (y-3*r) from hz)]
      exact (smoothStep_one ((le_div_iff₀ hr).mpr (by linarith only [hz]))).ge
    · rw [indicator_of_notMem (show z∉Iic (y-3*r) from hz)];exact (smoothStep_bounds _).1
  · rw [eq]
    apply integral_mono im ((integrable_const _).indicator measurableSet_Iic)
    intro z
    by_cases hz:z≤y
    · rw [indicator_of_mem (show z∈Iic y from hz)];exact (smoothStep_bounds _).2
    · rw [indicator_of_notMem (show z∉Iic y from hz)];exact (smoothStep_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hz)) hr.le)).le

theorem standard_cdf_increment {x y:ℝ} (h:x≤y):cdf (gaussianReal 0 1) y≤cdf (gaussianReal 0 1) x+(y-x):=by
  have E:Iic y ⊆ Iic x ∪ Icc x y:=by
    intro z hz
    rcases le_total z x with p|p
    · exact Or.inl p
    · exact Or.inr ⟨p,hz⟩
  rw [cdf_eq_real,cdf_eq_real]
  exact ((measureReal_mono E).trans (measureReal_union_le _ _)).trans (add_le_add_right (KiwiLean.P4a.standard_interval h) _)

theorem kolmogorov_of_smooth (ν:Measure ℝ) [IsProbabilityMeasure ν] {r e:ℝ} (hr:0<r)
    (H:∀y,|smoothedCDF ν r y-smoothedCDF (gaussianReal 0 1) r y|≤e) (x:ℝ):
    |cdf ν x-cdf (gaussianReal 0 1) x|≤e+3*r:=by
  let ρ:=gaussianReal 0 1
  have a:=smoothCDF_sandwich ν hr x
  have b:=smoothCDF_sandwich ρ hr x
  have c:=smoothCDF_sandwich ν hr (x+3*r)
  have d:=smoothCDF_sandwich ρ hr (x+3*r)
  rw [add_sub_cancel_right] at c d
  have j:=standard_cdf_increment (by linarith only [hr] : x-3*r≤x)
  have k:=standard_cdf_increment (by linarith only [hr] : x≤x+3*r)
  change |cdf ν x-cdf ρ x|≤_
  change cdf ρ x≤_ at j
  change cdf ρ (x+3*r)≤_ at k
  have W:=abs_le.mp (H x)
  have U:=abs_le.mp (H (x+3*r))
  change -e≤smoothedCDF ν r x-smoothedCDF ρ r x ∧ _ at W
  change _ ∧ smoothedCDF ν r (x+3*r)-smoothedCDF ρ r (x+3*r)≤e at U
  rw [abs_le]
  constructor <;>linarith only [b.1,a.2,c.1,d.2,W.1,U.2,j,k]
#print axioms kolmogorov_of_smooth
end KiwiLean.R033
