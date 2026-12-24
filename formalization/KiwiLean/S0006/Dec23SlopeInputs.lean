import KiwiLean.S0006.Dec23SlopeEndpoint
import KiwiLean.S0006.Dec23QuarticMass
import Mathlib.MeasureTheory.Function.L2Space

/-! Marginal-law form of the physical slope estimates. These statements can
be used directly with inverse-Gram product formulas on real coordinates. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
noncomputable section

abbrev XSpace (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin (n-1))
def onePoint (n : ℕ) (k : ℝ) : Measure (XSpace n) :=
  uniformIn (physicalBody (EuclideanSpace ℝ (Fin (n-1))) (alphaN n k))

lemma onePoint_prob {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1)
    (hZ : 0 < ∫ u, kernel n 0 k u) : IsProbabilityMeasure (onePoint n k) := by
  let F := EuclideanSpace ℝ (Fin (n-1))
  let : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  let T := physicalBody F (alphaN n k)
  have hd : Module.finrank ℝ F+1=n := by simp [F]; omega
  have hp : 0<scale n := sqrt_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (by omega)))
  have hv : 0<volume.real (ball (0:F) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hpos : 0 < volume.real T := by rw [physicalVolume hn hd hk]; positivity
  have h₀ : volume T≠0 := by intro hh; simp [measureReal_def,hh] at hpos
  have hf : volume T≠⊤ := by intro hh; simp [measureReal_def,hh] at hpos
  constructor; simp [onePoint,uniformIn,ENNReal.inv_mul_cancel h₀ hf,T,F]

def slopeCoordinate {n : ℕ} (p : XSpace n) : ℝ := p.1/‖p.2‖
def oneSlope (n : ℕ) (k : ℝ) : Measure ℝ := (onePoint n k).map slopeCoordinate

lemma slopeCoordinate_measurable (n : ℕ) : Measurable (@slopeCoordinate n) := by
  unfold slopeCoordinate; fun_prop

theorem onePoint_probability {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    IsProbabilityMeasure (onePoint n k) :=
  onePoint_prob hn hk (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) (normalization_lower hn hk))

lemma slope_pushforward (n : ℕ) (k : ℝ) :
    MeasurePreserving slopeCoordinate (onePoint n k) (oneSlope n k) :=
  ⟨slopeCoordinate_measurable n,rfl⟩

theorem oneSlope_probability {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    IsProbabilityMeasure (oneSlope n k) := by
  let : IsProbabilityMeasure (onePoint n k) := onePoint_probability hn hk
  unfold oneSlope; infer_instance

lemma scaled_power_integrable {n j : ℕ} (hn : 16≤n) (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1) :
    Integrable (fun p : XSpace n => (scaledSlope n p)^(2*j)) (onePoint n k) := by
  let F := EuclideanSpace ℝ (Fin (n-1))
  let : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  have hd : Module.finrank ℝ F+1=n := by simp [F]; omega
  have hi : IntegrableOn (fun p : XSpace n => (scaledSlope n p)^(2*j))
      (physicalBody F (alphaN n k)) :=
    (integrable_indicator_iff (phys_meas _)).1 (integrand_integrable hn hd hj hk)
  simpa only [onePoint,uniformIn,Measure.restrict_apply_univ] using (Integrable.to_average hi)

lemma slope_integral_zero (n : ℕ) (k : ℝ) : ∫ t : ℝ, t ∂oneSlope n k = 0 := by
  rw [oneSlope,integral_map (μ:=onePoint n k) (f:=fun t : ℝ => t)
    (slopeCoordinate_measurable n).aemeasurable (by fun_prop)]
  exact sampleSlope_mean_zero _

lemma slope_integral_sq (n : ℕ) (k : ℝ) : (∫ t : ℝ, t^2 ∂oneSlope n k) = rawSecond n k := by
  change (∫ t : ℝ, t^2 ∂((onePoint n k).map (@slopeCoordinate n))) =
    ∫ p : XSpace n, (slopeCoordinate p)^2 ∂onePoint n k
  exact integral_map (μ:=onePoint n k) (f:=fun t : ℝ => t^(2:ℕ))
    (slopeCoordinate_measurable n).aemeasurable (by fun_prop)

theorem integrable_slope_sq {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    Integrable (fun t : ℝ => t^2) (oneSlope n k) := by
  apply (integrable_map_measure (μ:=onePoint n k) (g:=fun t:ℝ => t^(2:ℕ))
    (by fun_prop) (slopeCoordinate_measurable n).aemeasurable).2
  have hi := scaled_power_integrable (j:=1) hn (by decide) hk
  have hh : 0<sqrt n := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have he (p : XSpace n) : (sqrt n)⁻¹*(scaledSlope n p)^2=(slopeCoordinate p)^2 := by
    unfold scaledSlope slopeCoordinate
    rw [mul_div_assoc,mul_pow,scale_sq,←mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]
  simpa only [Nat.mul_one,he,Function.comp_def] using hi.const_mul ((sqrt n)⁻¹)

theorem integrable_slope {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    Integrable (fun t : ℝ => t) (oneSlope n k) := by
  let : IsProbabilityMeasure (oneSlope n k) := oneSlope_probability hn hk
  exact ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (integrable_slope_sq hn hk)).integrable (by norm_num)

theorem physical_variance_limit {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) :
    Tendsto (fun n : ℕ => sqrt n * ∫ t : ℝ, t^2 ∂oneSlope n (ks n)) atTop
      (𝓝 ((∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u))) := by
  simpa only [slopeMoment_one_eq,slope_integral_sq] using
    slope_moment_limit (j:=1) hk hbound (by decide)

/-- A parameter-uniform bound, valid at every finite dimension n≥16. -/
theorem slopeMoment_uniform_bound {n j : ℕ} (hn : 16≤n) (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1) :
    slopeMoment n j k ≤ 4*(∫ u, majorant j u) := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hj' : (j:ℝ)≤2 := by exact_mod_cast hj
  have hd : 0 < (n:ℝ)-1-2*j := by linarith
  have hf : ((n:ℝ)-1)/((n:ℝ)-1-2*j) ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
  have he (u : ℝ) : 0≤kernel n j k u := by
    unfold kernel; split_ifs
    · exact mul_nonneg (even_pow_nonneg u j) (exp_pos _).le
    · exact le_rfl
  have hi : Integrable (kernel n j k) := (majorant_integrable j).mono' (kernel_measurable n j k).aestronglyMeasurable
    (ae_of_all _ (kernel_majorized hn hj hk))
  have hK : 0 ≤ ∫ u, kernel n j k u := integral_nonneg he
  have hU : (∫ u, kernel n j k u) ≤ ∫ u, majorant j u :=
    integral_mono hi (majorant_integrable j) (fun u => (le_abs_self _).trans (kernel_majorized hn hj hk u))
  have hZ := normalization_lower hn hk
  have hZp : 0 < ∫ u, kernel n 0 k u := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) hZ
  rw [slopeMoment_eq hn hj hk]
  apply (div_le_iff₀ hZp).2
  calc _ ≤ 2*(∫ u, majorant j u) := mul_le_mul hf hU hK (by norm_num)
       _ ≤ _ := by nlinarith [mul_nonneg (hK.trans hU) (sub_nonneg.mpr hZ)]

theorem physical_variance_bound {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    (∫ t : ℝ, t^2 ∂oneSlope n k) ≤ (4*(∫ u, majorant 1 u))/sqrt n := by
  have hp : (0:ℝ)<sqrt n := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  apply (le_div_iff₀ hp).2
  rw [mul_comm,slope_integral_sq,←slopeMoment_one_eq]
  exact slopeMoment_uniform_bound hn (by decide) hk

#print axioms physical_variance_bound
#print axioms slope_integral_zero
#print axioms integrable_slope_sq
#print axioms physical_variance_limit
end
end KiwiLean.S0006.Quartic
