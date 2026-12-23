import KiwiLean.S0006.ChiConcentration

/-! The two survival-law inputs for the codimension crossover. For fixed
positive d the normalized chi-square survival is continuous **at all real
thresholds**, since the gamma density has no atoms. For diverging d it
tends to the step at one *away from the jump*: nothing here assigns a
limit at threshold exactly one from the weak law. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable def chiSurvival (m s : ℝ) : ℝ :=
  (chiSquaredLaw m).real {x : ℝ | s≤x/m}

private theorem chiProb {m : ℝ} (hm : 0<m) :
    IsProbabilityMeasure (chiSquaredLaw m) :=
  isProbabilityMeasure_gammaMeasure (by linarith : 0<m/2) (by norm_num)

/-- The jump of a real CDF is its singleton mass, so a diffuse probability
measure has a continuous, not merely right-continuous, CDF. -/
private theorem atomless_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ : ℝ→ℝ) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq]
  have hzero : ENNReal.ofReal (cdf μ s-Function.leftLim (cdf μ) s)=0 := by
    rw [← (cdf μ).measure_singleton s,measure_cdf,measure_singleton]
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hzero))

theorem chiSurvival_eq_one_sub_cdf {m : ℝ} (hm : 0<m) (s : ℝ) :
    chiSurvival m s=1-cdf (chiSquaredLaw m) (s*m) := by
  let : IsProbabilityMeasure (chiSquaredLaw m) := chiProb hm
  let : NullSingletonClass (chiSquaredLaw m) := by
    unfold chiSquaredLaw gammaMeasure; infer_instance
  have he : {x : ℝ | s≤x/m} = (Iio (s*m))ᶜ := by
    ext x; change s≤x/m ↔ ¬x<s*m
    rw [le_div_iff₀ hm,not_lt]
  rw [chiSurvival,he,probReal_compl_eq_one_sub measurableSet_Iio,cdf_eq_real,
    measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (s*m)) :
      Iio (s*m)=ᵐ[chiSquaredLaw m] Iic (s*m))]

/-- Fixed-codimension Gamma survival; in particular this includes the
d=1 density singularity at zero. -/
theorem continuous_chiSurvival {m : ℝ} (hm : 0<m) : Continuous (chiSurvival m) := by
  let : IsProbabilityMeasure (chiSquaredLaw m) := chiProb hm
  let : NullSingletonClass (chiSquaredLaw m) := by
    unfold chiSquaredLaw gammaMeasure; infer_instance
  rw [show chiSurvival m=(fun s ↦ 1-cdf (chiSquaredLaw m) (s*m)) from
    funext (chiSurvival_eq_one_sub_cdf hm)]
  exact continuous_const.sub ((atomless_cdf _).comp (continuous_id.mul_const m))

private theorem relative_real_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ ↦ (chiSquaredLaw n).real {x : ℝ | ε≤|x/(n:ℝ)-1|}) atTop (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (chiSquared_relative_lln ε hε)
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using h

/-- Above the LLN threshold the closed upper tail vanishes. -/
theorem chiSquared_relative_survival_above_limit {s : ℝ} (hs : 1<s) :
    Tendsto (fun n : ℕ ↦ chiSurvival n s) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (relative_real_tail (s-1) (sub_pos.mpr hs))
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : IsProbabilityMeasure (chiSquaredLaw n) := chiProb (by exact_mod_cast hn)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change s≤x/(n:ℝ) at hx
  change s-1≤|x/(n:ℝ)-1|
  exact (sub_le_sub_right hx _).trans (le_abs_self _)

/-- Below the LLN threshold the closed upper tail tends to one. -/
theorem chiSquared_relative_survival_below_limit {s : ℝ} (hs : s<1) :
    Tendsto (fun n : ℕ ↦ chiSurvival n s) atTop (𝓝 1) := by
  let T (n : ℕ) := (chiSquaredLaw n).real {x : ℝ | 1-s≤|x/(n:ℝ)-1|}
  have ht : Tendsto (fun n ↦ 1-T n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (relative_real_tail (1-s) (sub_pos.mpr hs))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : IsProbabilityMeasure (chiSquaredLaw n) := chiProb (by exact_mod_cast hn)
    let S := {x : ℝ | s≤x/(n:ℝ)}
    have meas : MeasurableSet S := measurableSet_le measurable_const (measurable_id.div_const _)
    have hc := probReal_compl_eq_one_sub (μ:=chiSquaredLaw n) meas
    have le : (chiSquaredLaw n).real Sᶜ ≤ T n := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      change ¬s≤x/(n:ℝ) at hx
      change 1-s≤|x/(n:ℝ)-1|
      linarith only [lt_of_not_ge hx,neg_le_abs (x/(n:ℝ)-1)]
    change 1-T n ≤ (chiSquaredLaw n).real S
    linarith only [hc,le]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : IsProbabilityMeasure (chiSquaredLaw n) := chiProb (by exact_mod_cast hn)
    exact measureReal_le_one

/-- Local formulation for the random-threshold lemma: choose the constant
limiting survival on the entire neighborhood, without trying to extend
its continuity across the jump at one. -/
theorem chiSurvival_local_below {d : ℕ→ℕ} (hd : Tendsto d atTop atTop)
    {s : ℝ} (hs : s<1) :
    ∃ ρ>0, ∀ t : ℝ, dist t s<ρ →
      Tendsto (fun n ↦ chiSurvival (d n) t) atTop (𝓝 1) := by
  refine ⟨1-s,sub_pos.mpr hs,fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  exact (chiSquared_relative_survival_below_limit (by linarith [le_abs_self (t-s)])).comp hd

theorem chiSurvival_local_above {d : ℕ→ℕ} (hd : Tendsto d atTop atTop)
    {s : ℝ} (hs : 1<s) :
    ∃ ρ>0, ∀ t : ℝ, dist t s<ρ →
      Tendsto (fun n ↦ chiSurvival (d n) t) atTop (𝓝 0) := by
  refine ⟨s-1,sub_pos.mpr hs,fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  exact (chiSquared_relative_survival_above_limit (by linarith [neg_le_abs (t-s)])).comp hd

#print axioms continuous_chiSurvival
#print axioms chiSurvival_local_below
#print axioms chiSurvival_local_above
end KiwiLean.S0006
