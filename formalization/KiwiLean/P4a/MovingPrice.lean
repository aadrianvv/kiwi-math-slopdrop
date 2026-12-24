import KiwiLean.P4a.KernelCompose

/-! Conditional transition prices for time-dependent barriers. A block
need not impose tests at its endpoints, so its reference law is unrestricted. -/
namespace KiwiLean.P4a.Moving

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {Z : ℝ → Ω → S} {g : S → ℝ}
    [Countable ι]

def block (Z : ℝ → Ω → S) (g : S → ℝ) (q b : ι → ℝ) (s : ℝ) : Set Ω :=
  {ω | ∀ i, g (Z (s+q i) ω) ≤ b i}

theorem block_meas (hZ : ∀ s, Measurable (Z s)) (hg : Measurable g)
    (q b : ι → ℝ) (s : ℝ) : MeasurableSet (block Z g q b s) := by
  simp only [block,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (hg.comp (hZ _)) measurable_const

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem priced (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ s, Measurable (Z s)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q b : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t)
    {K : S × S → ℝ} (hK : Measurable K) (s : ℝ)
    (hp : (P.restrict (block Z g q b s)).map (fun ω => (Z s ω,Z (s+t) ω)) =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal (K p)))
    {f : S → ℝ≥0∞} (hf : Measurable f) {W : Prior S → ℝ≥0∞}
    (hW : Measurable W) :
    (∫⁻ ω in block Z g q b s, W (prior Z s ω) * f (Z (s+t) ω) ∂P) =
      ∫⁻ ω, W (prior Z s ω) * price μ K f (Z s ω) ∂P := by
  let Q : Option ι → ℝ := fun | none => t | some i => q i
  let A : Set (Option ι → S) := {y | ∀ i, g (y (some i)) ≤ b i}
  let F : (Option ι → S) → ℝ≥0∞ := A.indicator (fun y => f (y none))
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (hg.comp (measurable_pi_apply (some i))) measurable_const
  have hF : Measurable F := (hf.comp (measurable_pi_apply none)).indicator hA
  have hQ : ∀ i, 0 ≤ Q i := by rintro (_|i); exact ht; exact hq i
  obtain ⟨k,hk,h⟩ := hm.future hs hZ Q hQ hF
  have hid (s : ℝ) (ω : Ω) :
      F (fun i => Z (s+Q i) ω) =
        (block Z g q b s).indicator (fun ω => f (Z (s+t) ω)) ω := by
    by_cases hw : ω ∈ block Z g q b s
    · have hwa : (fun i => Z (s+Q i) ω) ∈ A := hw
      dsimp only [F]
      rw [indicator_of_mem hwa, indicator_of_mem hw]
    · have hwa : (fun i => Z (s+Q i) ω) ∉ A := hw
      dsimp only [F]
      rw [indicator_of_notMem hwa, indicator_of_notMem hw]
  have hsimp (s : ℝ) (U : Prior S → ℝ≥0∞) (hU : Measurable U) :
      (∫⁻ ω in block Z g q b s, U (prior Z s ω) * f (Z (s+t) ω) ∂P) =
        ∫⁻ ω, U (prior Z s ω) * k (Z s ω) ∂P := by
    refine Eq.trans ?_ (h s U hU)
    rw [← lintegral_indicator (block_meas hZ hg q b s)]
    apply lintegral_congr
    intro ω
    rw [hid]
    by_cases hw : ω ∈ block Z g q b s
    · rw [indicator_of_mem hw,indicator_of_mem hw]
    · rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]
  have he : k =ᵐ[μ] price μ K f := by
    apply equal_price hk (price_meas hK hf)
    intro a ha
    have h₀ := hsimp s (fun z => a (z ⟨0,mem_Iic.mpr le_rfl⟩))
      (ha.comp (measurable_pi_apply _))
    simp only [prior,add_zero] at h₀
    rw [price_pair (hZ s) (hZ (s+t)) hK hp ha hf] at h₀
    have hmap := lintegral_map (μ := P) (ha.mul hk) (hZ s)
    rw [(hl s).map_eq] at hmap
    exact hmap.trans h₀.symm
  rw [hsimp s W hW]
  have he' : k =ᵐ[P.map (Z s)] price μ K f := by rw [(hl s).map_eq]; exact he
  exact lintegral_congr_ae (EventuallyEq.rfl.mul (ae_of_ae_map (hl s).aemeasurable he'))

#print axioms priced
end
end KiwiLean.P4a.Moving
