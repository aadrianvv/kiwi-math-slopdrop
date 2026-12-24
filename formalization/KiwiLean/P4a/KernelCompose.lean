import KiwiLean.P4a.KernelPrice

/-! Composition of killed two-endpoint densities for adjoining
countable windows. A change of dense grid may be made modulo null sets. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S ι κ : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {K L M : S × S → ℝ} {D : Set S}
    {f u : S → ℝ≥0∞} {Z : ℝ → Ω → S} {g : S → ℝ} {a b : ℝ}
    [Countable ι] [Countable κ]

omit [MeasurableSpace Ω] in
theorem prior_weight (hg : Measurable g) (q : ι → ℝ) (ha : 0 ≤ a) (hq : ∀ i, q i ≤ a)
    (hu : Measurable u) (Z : ℝ → Ω → S) :
    ∃ W : Prior S → ℝ≥0∞, Measurable W ∧ ∀ ω, W (prior Z a ω) =
      (window Z g q 0).indicator (fun ω ↦ u (Z 0 ω)) ω := by
  let r (i : ι) : Iic (0 : ℝ) := ⟨q i-a,mem_Iic.mpr (sub_nonpos.mpr (hq i))⟩
  let d : Iic (0 : ℝ) := ⟨-a,mem_Iic.mpr (neg_nonpos.mpr ha)⟩
  let E := {z : Prior S | ∀ i, g (z (r i)) ≤ 0}
  have he : MeasurableSet E := by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hg.comp (measurable_pi_apply (r i))) measurable_const
  refine ⟨E.indicator (fun z ↦ u (z d)),(hu.comp (measurable_pi_apply d)).indicator he,
    fun ω ↦ ?_⟩
  have he' : prior Z a ω ∈ E ↔ ω ∈ window Z g q 0 := by
    change (∀ i, g (Z (a+(q i-a)) ω) ≤ 0) ↔ _
    simp [window]
  by_cases hw : ω ∈ window Z g q 0
  · rw [indicator_of_mem (he'.mpr hw),indicator_of_mem hw]
    simp [prior,d]
  rw [indicator_of_notMem (mt he'.mp hw),indicator_of_notMem hw]

theorem price_indicator (μ : Measure S) (hD : MeasurableSet D)
    (K : S × S → ℝ) (f : S → ℝ≥0∞) :
    price (μ.restrict D) K (D.indicator f) = price (μ.restrict D) K f := by
  funext x
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with y hy
  rw [indicator_of_mem hy]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem MarkovState.compose (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q : ι → ℝ) (r : κ → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ i, q i ≤ a) (hr : ∀ i, 0 ≤ r i)
    (hD : MeasurableSet D) (hK : Measurable K) (hL : Measurable L) (hM : Measurable M)
    (hp : (P.restrict (window Z g q 0)).map (fun ω ↦ (Z 0 ω,Z a ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K p)))
    (hp' : (P.restrict (window Z g r 0)).map (fun ω ↦ (Z 0 ω,Z b ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (L p)))
    (hp'' : (P.restrict (window Z g q 0 ∩ window Z g r a)).map (fun ω ↦ (Z 0 ω,Z (a+b) ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (M p)))
    (hf : Measurable f) :
    price (μ.restrict D) M f =ᵐ[μ.restrict D]
      price (μ.restrict D) K (price (μ.restrict D) L f) := by
  refine equal_price (price_meas hM hf) (price_meas hK (price_meas hL hf))
    fun u hu ↦ ?_
  obtain ⟨W,hW,he⟩ := prior_weight hg q ha hq hu Z
  have hw := hm.priced hs hZ hl hg r hr hb hD hL hp' hf a hW
  have hrw (ρ : Measure Ω) (v : Ω → ℝ≥0∞) :
      (∫⁻ ω, W (prior Z a ω) * v ω ∂ρ) = ∫⁻ ω in window Z g q 0, u (Z 0 ω) * v ω ∂ρ := by
    rw [← lintegral_indicator (window_meas hZ hg q 0)]
    exact lintegral_congr fun ω ↦ by rw [he,indicator_mul_left]
  rw [hrw _ (fun ω ↦ f (Z (a+b) ω)),
    hrw _ (fun ω ↦ D.indicator (price (μ.restrict D) L f) (Z a ω)),
    Measure.restrict_restrict (window_meas hZ hg q 0)] at hw
  rw [price_pair (hZ 0) (hZ (a+b)) hM hp'' hu hf,
    price_pair (hZ 0) (hZ a) hK hp hu ((price_meas hL hf).indicator hD),
    price_indicator μ hD] at hw
  exact hw

#print axioms MarkovState.compose
end
end KiwiLean.P4a
