import KiwiLean.P5b.Comparison

/-! The prediction has positive leading coefficient. Ratios to the
entire proposed two-term expression, not just its leading scale, go
to zero both for the mean and for the pathwise statistic. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory Filter Real Topology
noncomputable section

def prediction (n : ℕ) := exp (-1) * √n * log n + 1/2 * √n

theorem prediction_zero {L : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ L n / (√n * log n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ L n / prediction n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := (tendsto_const_nhds (x := exp (-1))).add
    ((tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop ht)
  rw [add_zero] at hd
  have he := h.div hd (exp_pos _).ne'
  rw [zero_div] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  change L n / (√n * log n) / (exp (-1) + 1/2 / log n) = _
  rw [← div_mul_eq_div_div,prediction]
  congr 1
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem Comparison.refutation (h : Comparison X μ) (hi : IID X μ) :
    Tendsto (fun n ↦ strictMean X μ n / prediction n) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (strictLis n (sample X ω):ℝ) / prediction n)
      atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun n ω ↦ (strictLis n (sample X ω):ℝ) / prediction n)
      atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure μ := hi.indep.isProbabilityMeasure
  have ha : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (strictLis n (sample X ω):ℝ) / prediction n)
      atTop (𝓝 0) :=
    h.almost.mono fun ω hw ↦ prediction_zero (L := fun n ↦ strictLis n (sample X ω)) hw
  refine ⟨prediction_zero h.mean,ha,tendstoInMeasure_of_tendsto_ae ?_ ha⟩
  intro n
  refine ((hi.integrable_lis n).div_const (prediction n)).aestronglyMeasurable.congr ?_
  filter_upwards [h.strict] with ω hw
  simp only [hw]

theorem Comparison.lower_probability (h : Comparison X μ) (hi : IID X μ) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      1/2 ≤ μ.real {ω | c * √n * (log n)^(3/4:ℝ) ≤ (strictLis n (sample X ω):ℝ)} := by
  have : IsProbabilityMeasure μ := hi.indep.isProbabilityMeasure
  obtain ⟨c,C,hc,_,hb⟩ := h.rates.1
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [hb] with n hn
  let a := c/4 * √n * (log n)^(3/4:ℝ)
  let A := {ω | a ≤ (strictLis n (sample X ω):ℝ)}
  have he : μ.real Aᶜ ≤ 2/4 := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono_ae ?_)) (hn.2.2 4 (by norm_num)).2
    filter_upwards [h.strict] with ω hw
    intro hs
    change ¬a ≤ (strictLis n (sample X ω):ℝ) at hs
    rw [hw] at hs
    exact (lt_of_not_ge hs).trans_eq (by unfold a; ring)
  have ht := measureReal_union_le (μ := μ) A Aᶜ
  rw [Set.union_compl_self,probReal_univ] at ht
  change 1/2 ≤ μ.real A
  linarith only [he,ht]

#print axioms Comparison.refutation
#print axioms Comparison.lower_probability
end
end KiwiLean.P5b
