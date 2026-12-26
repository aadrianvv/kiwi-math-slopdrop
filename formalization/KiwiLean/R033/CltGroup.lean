import KiwiLean.R033.CltCascade
import KiwiLean.R033.CltSmoothing
import Mathlib.Probability.Distributions.Gaussian.Real
/-! An effective Kolmogorov coupling input for standardized sums of
arbitrary iid real coefficients with a finite third absolute moment.
The smoothing exponent is weaker than Berry--Esseen but remains
polynomial in the exponentially spaced Kac blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory ProbabilityTheory
def normalizedSum (ν:Measure ℝ) (n:ℕ):Measure ℝ:=(iidSumLaw ν n).map (fun z=>z/√(n:ℝ))
instance normSum_prob (ν:Measure ℝ) [IsProbabilityMeasure ν] (n:ℕ):IsProbabilityMeasure (normalizedSum ν n):=by unfold normalizedSum;infer_instance
theorem gaussian_sum_law (n:ℕ):iidSumLaw (gaussianReal 0 1) n=gaussianReal 0 (n:NNReal):=by
  induction n with
  | zero=>simp [iidSumLaw]
  | succ n ih=>rw [iidSumLaw,ih,gaussianReal_conv_gaussianReal];simp [Nat.cast_succ,add_comm]
theorem gaussian_normalizedSum {n:ℕ} (h:0<n):normalizedSum (gaussianReal 0 1) n=gaussianReal 0 1:=by
  rw [normalizedSum,gaussian_sum_law,gaussianReal_map_div_const,zero_div]
  congr 1
  apply NNReal.coe_injective
  change (n:ℝ)/(√(n:ℝ))^2=1
  rw [Real.sq_sqrt (Nat.cast_nonneg n),div_self (by exact_mod_cast h.ne')]
theorem cdf_mean_sum (ν:Measure ℝ) [IsProbabilityMeasure ν] (n:ℕ) (r y:ℝ):
    smoothedCDF (normalizedSum ν n) r y = stepAvg (iidSumLaw ν n) (y/r) (-1/(r*√(n:ℝ))):=by
  have sm:Continuous (fun z:ℝ=>smoothStep ((y-z)/r)):=smoothStep_continuous.comp (show Continuous (fun z:ℝ=>(y-z)/r) by fun_prop)
  rw [smoothedCDF,normalizedSum,integral_map (by fun_prop) sm.aestronglyMeasurable]
  apply integral_congr_ae;filter_upwards with z
  congr 1;simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem iid_normal_kolmogorov (ν:Measure ℝ) [IsProbabilityMeasure ν] {n:ℕ} (hn:0<n)
    (H:MemLp (fun z:ℝ=>z) 2 ν) (J:Integrable (fun z:ℝ=>|z|^3) ν)
    (m1:(∫z,z ∂ν)=0) (m2:(∫z,z^2 ∂ν)=1) {r:ℝ} (hr:0<r) (x:ℝ):
    |cdf (normalizedSum ν n) x-cdf (gaussianReal 0 1) x| ≤
      (n:ℝ)*(((4/3:ℝ)*|-1/(r*√(n:ℝ))|^3)*((∫z,|z|^3 ∂ν)+(∫z,|z|^3 ∂gaussianReal 0 1)))+3*r:=by
  let G:=gaussianReal 0 1
  have g2:MemLp (fun z:ℝ=>z) 2 G:=memLp_id_gaussianReal' 2 (by norm_num)
  have g3:MemLp (fun z:ℝ=>z) (3:ℕ) G:=memLp_id_gaussianReal' 3 (by norm_num)
  have int3:Integrable (fun z:ℝ=>|z|^3) G:=by simpa only [Real.norm_eq_abs] using g3.integrable_norm_pow'
  have Eg:(∫z,z ∂G)=0:=integral_id_gaussianReal
  have Vg:(∫z,z^2 ∂G)=1:=by rw [←variance_of_integral_eq_zero g2.aemeasurable Eg];exact variance_fun_id_gaussianReal
  apply kolmogorov_of_smooth _ hr
  intro y
  rw [←gaussian_normalizedSum hn,cdf_mean_sum,cdf_mean_sum,gaussian_normalizedSum hn]
  exact replace_iid_steps ν G _ _ (fun u=>one_lindeberg_step ν G u _ (H.integrable (by norm_num))
    H.integrable_sq J (g2.integrable (by norm_num)) g2.integrable_sq int3 (m1.trans Eg.symm) (m2.trans Vg.symm)) n _
#print axioms iid_normal_kolmogorov
end KiwiLean.R033
