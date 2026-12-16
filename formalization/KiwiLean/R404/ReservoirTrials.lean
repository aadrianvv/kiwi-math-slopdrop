import KiwiLean.R404.ReservoirTerminal

/-! The probability calculation behind FISHER (4). Independent fresh
trials with uniformly positive successes give an exponential lower tail.
The geometric identification of the trials above a representative,
RSW success lower bounds, BK control of the representative mass, and
independence from the inner arm are kept as separate inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def trialCount (E : ι → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω

def attachmentRate : ℝ := 1/2 - Real.exp (-1)

theorem attachmentRate_pos : 0 < attachmentRate := by
  unfold attachmentRate
  have he : (2 : ℝ) < Real.exp 1 := by
    have hh := Real.add_one_lt_exp (x := 1) (by norm_num)
    norm_num at hh ⊢
    exact hh
  rw [Real.exp_neg, sub_pos, one_div]
  exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)).mpr
    (by simpa using he)

theorem measurable_trialCount {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    Measurable (trialCount E) := by
  unfold trialCount
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hE i)

omit [MeasurableSpace Ω] in
private theorem trialCount_nonneg (E : ι → Set Ω) (ω : Ω) : 0 ≤ trialCount E ω :=
  sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) ω

theorem integral_exp_neg_indicator {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) :
    (∫ ω, Real.exp (-S.indicator (fun _ => (1 : ℝ)) ω) ∂μ) =
      1 - (1 - Real.exp (-1)) * μ.real S := by
  have he (ω : Ω) : Real.exp (-S.indicator (fun _ => (1 : ℝ)) ω) =
      1 - (1 - Real.exp (-1)) * S.indicator (1 : Ω → ℝ) ω := by
    by_cases hw : ω ∈ S <;> simp [hw]
  simp_rw [he]
  have hi : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hS
  have hd : (∫ ω, 1 - (1 - Real.exp (-1)) * S.indicator (1 : Ω → ℝ) ω ∂μ) =
      (∫ _ω : Ω, (1 : ℝ) ∂μ) - ∫ ω, (1 - Real.exp (-1)) * S.indicator (1 : Ω → ℝ) ω ∂μ :=
    integral_sub (integrable_const 1) (hi.const_mul _)
  rw [hd, integral_const_mul, integral_indicator_one hS]
  simp

/-- Exact elementary Chernoff estimate, using the product of the
Laplace transforms of the success indicators. -/
theorem independent_trial_lower_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (ind : iIndepSet E μ)
    {p : ℝ} (hp : ∀ i, p ≤ μ.real (E i)) :
    μ.real {ω | trialCount E ω ≤ (p / 2) * (Fintype.card ι)} ≤
      Real.exp (-(attachmentRate * p * (Fintype.card ι))) := by
  let X (i : ι) := (E i).indicator (fun _ => (1 : ℝ))
  have hm (i : ι) : Measurable (X i) := measurable_const.indicator (hE i)
  have hi : iIndepFun X μ := ind.iIndepFun_indicator
  have he := hi.integral_fun_prod_comp (fun i => (hm i).aemeasurable)
    (f := fun _ x => Real.exp (-x))
    (fun _ => (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable)
  have h0 : 0 ≤ 1 - Real.exp (-1) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hx (i : ι) :
      (∫ ω, Real.exp (-X i ω) ∂μ) ≤ Real.exp (-(1 - Real.exp (-1)) * p) := by
    rw [integral_exp_neg_indicator (hE i)]
    linarith [mul_le_mul_of_nonneg_left (hp i) h0,
      Real.add_one_le_exp (-(1 - Real.exp (-1)) * p)]
  have he' : (∫ ω, Real.exp (-trialCount E ω) ∂μ) ≤
      Real.exp (-(1 - Real.exp (-1)) * p * (Fintype.card ι)) := by
    simp_rw [trialCount, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [he]
    calc
      _ ≤ ∏ _i : ι, Real.exp (-(1 - Real.exp (-1)) * p) :=
        Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun i _ => hx i
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, mul_comm (↑(Fintype.card ι) : ℝ)]
  have hj : Integrable (fun ω => Real.exp (-trialCount E ω)) μ := by
    have h := Real.continuous_exp.measurable.comp ((measurable_trialCount hE).neg)
    refine (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (trialCount_nonneg E ω)
  let t : ℝ := p / 2 * Fintype.card ι
  have hset : {ω | Real.exp (-t) ≤ Real.exp (-trialCount E ω)} =
      {ω | trialCount E ω ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, Real.exp_le_exp, neg_le_neg_iff]
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    hj (Real.exp (-t))
  rw [hset, mul_comm] at hM
  refine ((le_div_iff₀ (Real.exp_pos _)).mpr (hM.trans he')).trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  unfold t attachmentRate
  ring

/-- Weight the conditional trial bound by the mass of its representative
record. The measured bad part of the record must be contained in the
lower-tail event of its fresh trial count. -/
theorem conditional_trial_lower_tail {μ : Measure Ω} [IsFiniteMeasure μ]
    {R B : Set Ω} (hR : MeasurableSet R) {p : ℝ}
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (ind : μ R ≠ 0 → iIndepSet E μ[|R])
    (hp : ∀ i, μ R ≠ 0 → p ≤ (μ[|R]).real (E i))
    (hbad : B ⊆ {ω | trialCount E ω ≤ (p / 2) * (Fintype.card ι)}) :
    μ.real (R ∩ B) ≤ μ.real R * Real.exp (-(attachmentRate * p * (Fintype.card ι))) := by
  by_cases hm : μ R = 0
  · have h0 : μ.real R = 0 := by simp [measureReal_def, hm]
    rw [h0, zero_mul, measureReal_mono_null inter_subset_left h0]
  have : IsProbabilityMeasure μ[|R] := cond_isProbabilityMeasure hm
  have hh := (measureReal_mono hbad).trans
    (independent_trial_lower_tail hE (ind hm) (fun i => hp i hm))
  rw [measureReal_def, cond_apply hR, ENNReal.toReal_mul, ENNReal.toReal_inv] at hh
  have hpos : 0 < μ.real R := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top μ R)).mpr hm).symm
  have hdiv :
      μ.real (R ∩ B) / μ.real R ≤ Real.exp (-(attachmentRate * p * (Fintype.card ι))) := by
    simpa only [measureReal_def, div_eq_mul_inv, mul_comm] using hh
  simpa only [mul_comm] using (div_le_iff₀ hpos).mp hdiv

/-- FISHER (4), last probability step: sum the representative
contributions, then pay the independent inner arm. All constants are
left explicit. -/
theorem shell_failure_le_of_representatives {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A bad F : Set Ω} {repr badFor : ι → Set Ω} {P W q : ℝ}
    (cov : F ⊆ A ∩ bad) (rep : bad ⊆ ⋃ i, repr i ∩ badFor i)
    (ind : IndepSet A bad μ) (ha : μ.real A ≤ P) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hw : (∑ i, μ.real (repr i)) ≤ W)
    (hf : ∀ i, μ.real (repr i ∩ badFor i) ≤ μ.real (repr i) * q) :
    μ.real F ≤ P * W * q := by
  have hb : μ.real bad ≤ W * q := by
    calc
      _ ≤ μ.real (⋃ i, repr i ∩ badFor i) := measureReal_mono rep
      _ ≤ ∑ i, μ.real (repr i ∩ badFor i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, μ.real (repr i) * q := sum_le_sum fun i _ => hf i
      _ ≤ W * q := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw hq
  calc
    _ ≤ μ.real (A ∩ bad) := measureReal_mono cov
    _ = μ.real A * μ.real bad := by simp only [measureReal_def, ind.measure_inter_eq_mul, ENNReal.toReal_mul]
    _ ≤ P * (W*q) := mul_le_mul ha hb measureReal_nonneg hP
    _ = _ := by ring

#print axioms independent_trial_lower_tail
#print axioms conditional_trial_lower_tail
#print axioms shell_failure_le_of_representatives

end KiwiLean.R404
