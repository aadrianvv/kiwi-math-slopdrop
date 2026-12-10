module

public import KiwiLean.Wave36_4Support.Wave36_4FinalMeans
public import KiwiLean.Wave36_4Support.Wave36_4Limit
public import KiwiLean.Wave36_4Support.Wave36_4Clocks
public import KiwiLean.Wave36_4Support.Wave36_4Tail

@[expose] public section

open scoped Topology
open Filter MeasureTheory ProbabilityTheory Set Real
namespace KiwiLean.Wave36_4

/-- All conclusions for the literal uniform permutation law from the
specified Poisson/Busemann interface. The local stationary trace
event is related to three independent rate-one exponential clocks;
the desired survival density is a conclusion, not an input.
The construction of the underlying infinite process and verification
of its interface are not supplied by this theorem. -/
theorem first_point_limit_from_poisson_interface
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Ω → CoupledRanks) (W : TaggedWindow Ω)
    (σ : ∀ n : ℕ, Ω → PermSample n)
    (hσ : ∀ n, AEMeasurable (σ n) μ)
    (hU : ∀ n, μ.map (σ n) = uniformPerm n)
    (hLink : ∀ᵐ ω ∂μ, ∀ n, (C ω).normalized n = permutationPair n (σ n ω))
    (hZ : AEMeasurable (fun ω => (C ω).target) μ)
    (hValid : ∀ᵐ ω ∂μ, (C ω).Valid)
    (hFirst : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ,
      FirstPositive (W.start y ω) (W.before y ω) ∧ FirstPositive (C ω).r (W.after y ω))
    (hTrace : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ, (y < (C ω).jumpHeight) ↔
      (C ω).r ∈ W.before y ω ∧
        StationaryBarrierTrace (C ω).r (W.before y ω) (W.marks y ω) (W.after y ω))
    (hClock : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} =
        (clock.prod (clock.prod clock)).real (clockEvent A y))
    (hc : Antitone (fun n => expectedLengthLIS (n+1)-expectedLengthLIS n))
    (hf : Tendsto (fun n => expectedLengthLIS n/Real.sqrt n) atTop (𝓝 2)) :
    TendstoInDistribution permutationPair atTop (fun ω => (C ω).target) uniformPerm μ ∧
    (∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | (C ω).r ∈ A ∧ y < (C ω).jumpHeight} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y))) ∧
    (∀ y : ℝ, 0 ≤ y → μ.real {ω | y < (C ω).jumpHeight} = exp (-y)/(1+y)) ∧
    Tendsto (fun n => ∫ s, (permutationPair n s).2 ∂uniformPerm n) atTop
      (𝓝 (∫ y : ℝ in Ioi 0, exp (-y)/(1+y))) := by
  have hN (n : ℕ) : AEMeasurable (fun ω => (C ω).normalized n) μ :=
    ((permutationPair_measurable n).comp_aemeasurable (hσ n)).congr
      (hLink.mono (fun _ hw => (hw n).symm))
  obtain ⟨hDist,hJoint⟩ := coupled_joint_limit μ C W hN hZ hValid hFirst hTrace
    (fun y hy A hA => (hClock y hy A hA).trans (independent_clock_probability A hA y hy))
  have hLaw (n : ℕ) : μ.map (fun ω => (C ω).normalized n) =
      (uniformPerm n).map (permutationPair n) := by
    rw [Measure.map_congr (hLink.mono (fun _ hw => hw n))]
    change μ.map (permutationPair n ∘ σ n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (permutationPair_measurable n).aemeasurable
      (hσ n), hU]
  have hS (y : ℝ) (hy : 0 ≤ y) :
      μ.real {ω | y < (C ω).jumpHeight} = exp (-y)/(1+y) :=
    tagged_marginal_survival hJoint y hy
  exact ⟨transfer_to_uniform_permutations μ hDist hLaw,hJoint,hS,by
    have HR : ∀ᵐ ω ∂μ, 0 < (C ω).r := hValid.mono (fun _ hw => hw.rPos)
    have HY : ∀ᵐ ω ∂μ, 0 < (C ω).jumpHeight :=
      hValid.mono (fun ω hw => (C ω).jumpHeight_pos hw)
    have HRN : 0 ≤ᵐ[μ] (fun ω => (C ω).r) := HR.mono (fun _ hw => hw.le)
    have HYN : 0 ≤ᵐ[μ] (fun ω => (C ω).jumpHeight) := HY.mono (fun _ hw => hw.le)
    have hRT := rightmost_survival HY hJoint
    have hRI : Integrable (fun ω => (C ω).r) μ := integrable_of_exp_survival_le (measurable_fst.comp_aemeasurable hZ)
      HRN (fun y hy => (hRT y hy.le).le)
    have hYI : Integrable (fun ω => (C ω).jumpHeight) μ := integrable_of_exp_survival_le (measurable_snd.comp_aemeasurable hZ)
      HYN (fun y hy => by
        rw [hS y hy.le]
        exact div_le_self (exp_nonneg _) (by linarith))
    have hAE : ∀ᵐ ω ∂μ,
        Tendsto (fun n => permutationPair n (σ n ω)) atTop (𝓝 (C ω).target) := by
      filter_upwards [hValid,hLink] with ω hw hEq
      exact ((C ω).converges hw).congr (fun n => hEq n)
    exact uniform_minimum_mean μ σ hσ hU (fun ω => (C ω).r) (fun ω => (C ω).jumpHeight)
      hRI hYI HRN HYN (rightmost_mean_one hRI HRN hRT)
      (hAE.mono (fun _ hw => (continuous_fst.tendsto _).comp hw))
      (hAE.mono (fun _ hw => (continuous_snd.tendsto _).comp hw))
      (fun y hy => hS y hy.le) hc hf⟩

#print axioms first_point_limit_from_poisson_interface
end KiwiLean.Wave36_4
