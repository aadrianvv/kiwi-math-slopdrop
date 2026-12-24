import KiwiLean.P4a.MovingPrice

/-! Marginal prices for the final partial block, including zero duration.
No joint density at zero duration is asserted. -/
namespace KiwiLean.P4a.Moving

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {Z : ℝ → Ω → S} {g : S → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem terminal_weight {ι : Type} [Countable ι]
    (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ s, Measurable (Z s)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q b : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (s : ℝ) {v : S → ℝ≥0∞}
    (hv : Measurable v) (hp : (P.restrict (block Z g q b s)).map (Z s) = μ.withDensity v)
    {W : Prior S → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ ω in block Z g q b s, W (prior Z s ω) ∂P) =
      ∫⁻ ω, W (prior Z s ω) * v (Z s ω) ∂P := by
  let A : Set (ι → S) := {y | ∀ i, g (y i) ≤ b i}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (hg.comp (measurable_pi_apply i)) measurable_const
  obtain ⟨k,hk,h⟩ := hm.future hs hZ q hq (measurable_const.indicator hA :
    Measurable (A.indicator (fun _ => (1:ℝ≥0∞))))
  have hsimp (U : Prior S → ℝ≥0∞) (hU : Measurable U) :
      (∫⁻ ω in block Z g q b s, U (prior Z s ω) ∂P) =
      ∫⁻ ω, U (prior Z s ω) * k (Z s ω) ∂P := by
    refine Eq.trans ?_ (h s U hU)
    rw [← lintegral_indicator (block_meas hZ hg q b s)]
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ block Z g q b s
    · have hwa : (fun i => Z (s+q i) ω) ∈ A := hw
      rw [indicator_of_mem hw,indicator_of_mem hwa,mul_one]
    · have hwa : (fun i => Z (s+q i) ω) ∉ A := hw
      rw [indicator_of_notMem hw,indicator_of_notMem hwa,mul_zero]
  have he : k =ᵐ[μ] v := by
    apply equal_price hk hv
    intro a ha
    have h₀ := hsimp (fun z => a (z ⟨0,mem_Iic.mpr le_rfl⟩))
      (ha.comp (measurable_pi_apply _))
    simp only [prior,add_zero] at h₀
    rw [← lintegral_map ha (hZ s),hp,lintegral_withDensity_eq_lintegral_mul _ hv ha] at h₀
    have haa : Measurable (fun x => a x * k x) := ha.mul hk
    have hh := lintegral_map (μ := P) haa (hZ s)
    rw [(hl s).map_eq] at hh
    refine hh.trans (h₀.symm.trans ?_)
    exact lintegral_congr fun x => mul_comm _ _
  rw [hsimp W hW]
  have he' : k =ᵐ[P.map (Z s)] v := by rw [(hl s).map_eq]; exact he
  exact lintegral_congr_ae (EventuallyEq.rfl.mul (ae_of_ae_map (hl s).aemeasurable he'))


#print axioms terminal_weight
end
end KiwiLean.P4a.Moving
