import KiwiLean.S0006.Dec23EmpiricalChebyshev
import KiwiLean.S0006.Dec23SlopeInputs
import KiwiLean.S0006.Dec23QuarticMoments
import Mathlib.MeasureTheory.Integral.Gamma
import KiwiLean.S0006.PhysicalPolar

/-! The empirical squared latitude under the actual iid, uniform-in-volume
samples converges in probability for every divergent sample count. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
noncomputable section

def avgSq (n l : ℕ) (w : Fin l → XSpace n) : ℝ :=
  (∑ i, (scaledSlope n (w i))^2)/l

/-- The measured average in `empirical_slope_law` is exactly the squared
slope-vector norm divided by k/sqrt(n), with no asymptotic replacement. -/
lemma avgSq_eq_slopeEnergy (n l : ℕ) (w : Fin l → XSpace n) :
    avgSq n l w = (∑ i, ((w i).1/‖(w i).2‖)^2)/((l:ℝ)/sqrt n) := by
  have hv (p : XSpace n) : (scaledSlope n p)^2 = sqrt n*(p.1/‖p.2‖)^2 := by
    rw [scaledSlope,mul_div_assoc,mul_pow,scale_sq]
  unfold avgSq
  simp_rw [hv]
  rw [←Finset.mul_sum,div_div_eq_mul_div,mul_comm]

/-- Genuine finite-sample concentration in the original Lebesgue body,
including the observed fourth moment in the numerator. -/
theorem finite_empirical_chebyshev {n l : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1)
    (hl : 0<l) {eps : ℝ} (heps : 0<eps) :
    (Measure.pi (fun _ : Fin l => onePoint n k))
      {w | eps ≤ |avgSq n l w - slopeMoment n 1 k|} ≤
      ENNReal.ofReal (slopeMoment n 2 k/((l:ℝ)*eps^2)) := by
  let μ := onePoint n k
  let : IsProbabilityMeasure μ := onePoint_probability hn hk
  let X : XSpace n → ℝ := fun p => (scaledSlope n p)^2
  have hXmeas : AEStronglyMeasurable X μ := by
    apply Measurable.aestronglyMeasurable
    unfold X scaledSlope; fun_prop
  have hX2 : MemLp X 2 μ := by
    apply (memLp_two_iff_integrable_sq hXmeas).2
    change Integrable (fun p : XSpace n => ((scaledSlope n p)^2)^2) (onePoint n k)
    simp_rw [←pow_mul]
    exact scaled_power_integrable (j:=2) hn (by decide) hk
  have HC := iid_mean_chebyshev μ hX2 hl heps
  have hi : (∫ p, X p ∂μ)=slopeMoment n 1 k := rfl
  have hi2 : (∫ p, (X p)^2 ∂μ)=slopeMoment n 2 k := by
    change (∫ p : XSpace n, ((scaledSlope n p)^2)^2 ∂onePoint n k) =
      ∫ p : XSpace n, (scaledSlope n p)^(2*2) ∂onePoint n k
    simp_rw [←pow_mul]
  rw [hi,hi2] at HC
  exact HC

theorem empirical_slope_law {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => onePoint n (ks n)))
        {w | eps ≤ |avgSq n (l n) w - (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|})
      atTop (𝓝 0) := by
  let L (j : ℕ) := (∫ u, limitKernel j a u)/(∫ u, limitKernel 0 a u)
  have h1 := slope_moment_limit (j:=1) hk hbound (by decide)
  have h2 := slope_moment_limit (j:=2) hk hbound (by decide)
  have haeps : ∀ᶠ n in atTop, |slopeMoment n 1 (ks n)-L 1|<eps/2 :=
    (Metric.tendsto_nhds.1 h1 (eps/2) (half_pos heps)).mono (by intro n hn; exact hn)
  have hlreal : Tendsto (fun n => (l n:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hl
  have hrinv : Tendsto (fun n => ((l n:ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hlreal
  have hsmall : Tendsto (fun n => slopeMoment n 2 (ks n)/((l n:ℝ)*(eps/2)^2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
      using (h2.mul hrinv).div_const ((eps/2)^2)
  have hU := ENNReal.tendsto_ofReal hsmall
  rw [ENNReal.ofReal_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound,haeps,hl.eventually (eventually_gt_atTop (0:ℕ))]
    with n hn hb hMean hln
  have HC := finite_empirical_chebyshev hn hb hln (half_pos heps)
  apply le_trans ?_ HC
  apply measure_mono
  intro w hw
  change eps ≤ |avgSq n (l n) w - L 1| at hw
  change eps/2 ≤ |avgSq n (l n) w-slopeMoment n 1 (ks n)|
  linarith [abs_sub_le (avgSq n (l n) w) (slopeMoment n 1 (ks n)) (L 1)]

#print axioms empirical_slope_law
#print axioms finite_empirical_chebyshev
end
end KiwiLean.S0006.Quartic

/-! The exact zero-parameter crossover constant. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

lemma quartic_zero_integral (j : ℕ) :
    (∫ u, limitKernel j 0 u) =
      2 * ((1/8:ℝ)^(-(2*j+1:ℝ)/4) * (1/4) * Gamma ((2*j+1:ℝ)/4)) := by
  let f := limitKernel j 0
  have heven (u : ℝ) : f (-u)=f u := by
    change (-u)^(2*j)*exp (0*(-u)^2-(-u)^4/8) = u^(2*j)*exp (0*u^2-u^4/8)
    rw [pow_mul (-u) 2 j,pow_mul u 2 j,show (-u)^2=u^2 by ring,show (-u)^4=u^4 by ring]
  have hneg : (∫ u in Iic 0, f u) = ∫ u in Ioi 0, f u := by
    simpa only [neg_zero,heven] using (integral_comp_neg_Ioi 0 f).symm
  have H := integral_rpow_mul_exp_neg_mul_rpow (p:=4) (q:=((2*j:ℕ):ℝ)) (b:=1/8)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*j)]) (by norm_num)
  have HI : (∫ u in Ioi 0, f u) =
      (1/8:ℝ)^(-(2*j+1:ℝ)/4) * (1/4) * Gamma ((2*j+1:ℝ)/4) := by
    convert H using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp [f,limitKernel]
      rw [Real.rpow_natCast,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      congr 2; ring
    · push_cast; rfl
  change (∫ u, f u) = _
  rw [←integral_add_compl (s:=Ioi 0) measurableSet_Ioi (limit_integrable j (show (0:ℝ)≤1 by norm_num)),compl_Ioi,hneg,HI]
  ring

theorem quartic_second_zero :
    (∫ u, limitKernel 1 0 u)/(∫ u, limitKernel 0 0 u) = sqrt 8 * Gamma (3/4) / Gamma (1/4) := by
  rw [quartic_zero_integral,quartic_zero_integral]
  norm_num only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,zero_add]
  have hp : (0:ℝ)<1/8 := by norm_num
  have hr : (1/8:ℝ)^(-(3/4:ℝ)) = sqrt 8 * (1/8:ℝ)^(-(1/4:ℝ)) := by
    rw [show -(3/4:ℝ)=-(1/2:ℝ) + -(1/4:ℝ) by ring,Real.rpow_add hp]
    congr 1
    rw [Real.rpow_neg hp.le,←Real.inv_rpow hp.le,show (1/8:ℝ)⁻¹ = 8 by norm_num,sqrt_eq_rpow]
  have hb := Real.rpow_pos_of_pos hp (-(1/4:ℝ))
  have cancel (x b A B : ℝ) (hb' : b≠0) :
      2*(x*b*(1/4)*A)/(2*(b*(1/4)*B)) = x*A/B := by
    rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ)≠0)]
    rw [show x*b*(1/4)*A = (b*(1/4))*(x*A) by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero hb' (by norm_num : (1/4:ℝ)≠0))
  rw [hr]
  exact cancel _ _ _ _ hb.ne'

#print axioms quartic_second_zero
end
end KiwiLean.S0006.Quartic

namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
noncomputable section

/-- The same physical marginal used by the transverse angular disintegration. -/
theorem oneSlope_actual (n : ℕ) (k : ℝ) :
    oneSlope n k = physicalSlopeLaw (Fin (n-1)) (alphaN n k) := rfl

/-- Raw energy under the exact iid slope product measure, rather than a
hypothetical scalar array with the same moments. -/
theorem empirical_slope_coordinates {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => oneSlope n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|}) atTop (𝓝 0) := by
  refine (empirical_slope_law hk hbound hl heps).congr' ?_
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound] with n hn hb
  let : IsProbabilityMeasure (oneSlope n (ks n)) := oneSlope_probability hn hb
  let e (h : Fin (l n) → ℝ) := (∑ i, h i^2)/((l n:ℝ)/sqrt n)
  let m := (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hA : MeasurableSet {h : Fin (l n)→ℝ | eps ≤ |e h - m|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (he.sub_const m))
  have H := measurePreserving_pi (fun _ : Fin (l n) => onePoint n (ks n))
    (fun _ => oneSlope n (ks n)) (fun _ => slope_pushforward n (ks n))
  have Hset := H.measure_preimage hA.nullMeasurableSet
  simpa only [preimage_ofPred_eq,slopeCoordinate,←avgSq_eq_slopeEnergy,e,m] using Hset

/-- The same energy convergence, literally in the product marginal used in
the verified angular/Gaussian splitting theorem. -/
theorem empirical_actual_slope_columns {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (physicalSlopeColumns (Fin (n-1)) (Fin (l n)) (alphaN n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|}) atTop (𝓝 0) :=
  empirical_slope_coordinates hk hbound hl heps

#print axioms empirical_actual_slope_columns
/-- The two near-full-dimensional regimes use the explicit zero-parameter
constant, without an abstract moment constant left as an input. -/
theorem empirical_slope_coordinates_zero {ks : ℕ→ℝ} (hk : Tendsto ks atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => oneSlope n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               sqrt 8 * Gamma (3/4) / Gamma (1/4)|}) atTop (𝓝 0) := by
  rw [←quartic_second_zero]
  exact empirical_slope_coordinates hk hbound hl heps

#print axioms empirical_slope_coordinates_zero
#print axioms physical_variance_limit
#print axioms empirical_slope_coordinates
#print axioms quartic_second_zero
end
end KiwiLean.S0006.Quartic
