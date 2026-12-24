import KiwiLean.P4a.LevelExpansion

/-! No pathwise or negative-time normalization is needed of a process
given on the nonnegative axis. Use the same measurable null set for
every time when passing to an everywhere continuous version. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped NNReal
noncomputable section

universe u

theorem positive_time_model {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (hg : IsGaussianProcess X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hz : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hr : ∀ s t, cov[X s,X t;P] = fractionalCov H s t) :
    ∃ F : FBM.{u} H, ∀ T : ℝ,
      P.real {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → X t ω ≤ 1} = survivalProb F T := by
  obtain ⟨N,hs,hn,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let B (t : ℝ) := Nᶜ.indicator (X t.toNNReal)
  have hg' : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hN
  have he (t : ℝ) : X t.toNNReal =ᵐ[P] B t := by
    filter_upwards [hg'] with ω hω
    exact (indicator_of_mem hω _).symm
  have hB (ω : Ω) : Continuous (fun t ↦ B t ω) := by
    by_cases hw : ω ∈ Nᶜ
    · have h : Continuous (fun t ↦ X t ω) := by
        by_contra hb
        exact hw (hs hb)
      simpa only [B,indicator_of_mem hw,Function.comp_def] using h.comp continuous_real_toNNReal
    · simp only [B,indicator_of_notMem hw]
      exact continuous_const
  have hsecond (s t : ℝ) (ha : 0 ≤ s) (hb : 0 ≤ t) :
      ∫ ω, B s ω * B t ω ∂P = fractionalCov H s t := by
    have hh := hr s.toNNReal t.toNNReal
    rw [covariance_eq_sub (hg.hasGaussianLaw_eval _).memLp_two
          (hg.hasGaussianLaw_eval _).memLp_two,hz,zero_mul,sub_zero,
        Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb] at hh
    exact (integral_congr_ae ((he s).symm.mul (he t).symm)).trans hh
  let F : FBM H := ⟨Ω,P,B,fun t ↦ (hm _).indicator hn.compl,hB,
    (hg.comp_right Real.toNNReal).congr he,
    fun t ↦ (integral_congr_ae (he t).symm).trans (hz _),hsecond⟩
  refine ⟨F,fun T ↦ ?_⟩
  unfold survivalProb levelOne Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hg'] with ω hω
  change (∀ t : ℝ≥0, (t : ℝ) ≤ T → X t ω ≤ 1) = (∀ t ∈ Icc 0 T, B t ω ≤ 1)
  simp only [B,indicator_of_mem hω]
  apply propext
  constructor
  · intro h t ht
    exact h _ ((Real.coe_toNNReal _ ht.1).trans_le ht.2)
  intro h t ht
  simpa only [Real.toNNReal_coe] using h t ⟨t.2,ht⟩

#print axioms positive_time_model
end
end KiwiLean.P4a
