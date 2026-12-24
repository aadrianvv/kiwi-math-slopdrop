import KiwiLean.R404.ReservoirLaplaceTrials
import KiwiLean.R404.ReservoirRecords

/-! Conditional characteristic damping on actual exterior records,
followed by a comparison to unconditioned supporting strips. This
uses counts on a whole record, not conditioning on trial success. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal BigOperators ProbabilityTheory

namespace KiwiLean.R404
variable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype J]

theorem record_shellCharacteristic_le_actual_trials {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℕ∞} (R : ReservoirPartition μ Set.univ V ι)
    (hV : Measurable V) (finiteV : ∀ ω, V ω ≠ ⊤)
    (θ : ℝ) {s q : ℝ} (hs : 0 ≤ s)
    (hGap : ∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
      ∂μ[|R.record i]‖ ≤ Real.exp (-s))
    (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j)) (ind : iIndepSet E μ)
    (hprob : ∀ j, q ≤ μ.real (E j))
    (hcount : ∀ i, ∀ᵐ ω ∂μ.restrict (R.record i), trialCount E ω ≤ (R.count i:ℝ)) :
    ‖shellCharacteristic (measuredShellMass μ Set.univ V) θ‖ ≤
      Real.exp (-(1-Real.exp (-s))*q*(Fintype.card J)) := by
  let F (ω : Ω) := Real.exp (-s*trialCount E ω)
  have hF : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (Real.continuous_exp.measurable.comp
      ((measurable_const (a := -s)).mul (measurable_trialCount hE))).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      unfold F
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
        (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) ω))
  have hCov : (⋃ i, R.record i) = Set.univ := by
    rw [R.covers]
    exact Set.eq_univ_of_forall (fun ω => ⟨Set.mem_univ _,finiteV ω⟩)
  have hRest :
      (∑ i, μ.real (R.record i) * Real.exp (-(s*(R.count i:ℝ)))) ≤ ∫ ω, F ω ∂μ := by
    have hSum : (∑ i, ∫ ω in R.record i, F ω ∂μ) = ∫ ω, F ω ∂μ := by
      calc
        _ = ∫ ω in ⋃ i, R.record i, F ω ∂μ :=
          (integral_iUnion_fintype R.measurable_record R.disjoint_record
            (fun _ => hF.integrableOn)).symm
        _ = _ := by rw [hCov, setIntegral_univ]
    rw [← hSum]
    apply sum_le_sum
    intro i _
    rw [← show (∫ _ω in R.record i, Real.exp (-(s*(R.count i:ℝ))) ∂μ) =
      μ.real (R.record i) * Real.exp (-(s*(R.count i:ℝ))) from by
        rw [setIntegral_const,smul_eq_mul]]
    exact integral_mono_ae (integrable_const _) hF.integrableOn
      ((hcount i).mono fun ω hω => Real.exp_le_exp.mpr
        (by simpa only [neg_mul] using mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hs)))
  have hh : ‖shellCharacteristic (measuredShellMass μ Set.univ V) θ‖ ≤
      ∑ i, μ.real (R.record i) * Real.exp (-(s*(R.count i:ℝ))) := by
    simpa only [← Real.exp_nat_mul,mul_neg,mul_comm (s:ℝ)] using
      R.shellCharacteristic_le_pow_count MeasurableSet.univ hV θ hGap
  exact hh.trans (hRest.trans (independent_trial_laplace_le hE ind hs hprob))

#print axioms record_shellCharacteristic_le_actual_trials
end KiwiLean.R404
