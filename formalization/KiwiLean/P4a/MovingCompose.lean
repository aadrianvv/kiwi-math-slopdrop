import KiwiLean.P4a.MovingPrice
import KiwiLean.P4a.KernelAction

/-! Composition for adjoining windows with different moving barriers.
Each prefix describes a countable family of past tests, including no tests. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω S ι κ : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {Z : ℝ → Ω → S} {g : S → ℝ}
    [Countable ι] [Countable κ]

omit [MeasurableSpace Ω] in
theorem prior_block_weight (hg : Measurable g) (q b : ι → ℝ) {a s : ℝ}
    (ha : 0 ≤ a) (hq : ∀ i, q i ≤ a) {u : S → ℝ≥0∞}
    (hu : Measurable u) :
    ∃ W : Prior S → ℝ≥0∞, Measurable W ∧ ∀ ω, W (prior Z (s+a) ω) =
      (block Z g q b s).indicator (fun ω => u (Z s ω)) ω := by
  let r (i : ι) : Iic (0 : ℝ) := ⟨q i-a,mem_Iic.mpr (sub_nonpos.mpr (hq i))⟩
  let d : Iic (0 : ℝ) := ⟨-a,mem_Iic.mpr (neg_nonpos.mpr ha)⟩
  let A := {z : Prior S | ∀ i, g (z (r i)) ≤ b i}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (hg.comp (measurable_pi_apply (r i))) measurable_const
  refine ⟨A.indicator (fun z => u (z d)),(hu.comp (measurable_pi_apply d)).indicator hA,
    fun ω => ?_⟩
  have he : prior Z (s+a) ω ∈ A ↔ ω ∈ block Z g q b s := by
    change (∀ i, g (Z ((s+a)+(q i-a)) ω) ≤ b i) ↔ _
    have hpos (i : ι) : (s+a)+(q i-a) = s+q i := by ring
    simp [block, hpos]
  by_cases hw : ω ∈ block Z g q b s
  · rw [indicator_of_mem (he.mpr hw),indicator_of_mem hw]
    simp [prior,d,add_assoc]
  · rw [indicator_of_notMem (mt he.mp hw),indicator_of_notMem hw]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem compose_price (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ t, HasLaw (Z t) μ P) (hg : Measurable g)
    (q b : ι → ℝ) (r c : κ → ℝ) {s a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hq : ∀ i, q i ≤ a) (hr : ∀ i, 0 ≤ r i)
    {K L M : S × S → ℝ} (hK : Measurable K) (hL : Measurable L) (hM : Measurable M)
    (hp : (P.restrict (block Z g q b s)).map (fun ω => (Z s ω,Z (s+a) ω)) =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal (K p)))
    (hp' : (P.restrict (block Z g r c (s+a))).map (fun ω => (Z (s+a) ω,Z (s+a+t) ω)) =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal (L p)))
    (hp'' : (P.restrict (block Z g q b s ∩ block Z g r c (s+a))).map
      (fun ω => (Z s ω,Z (s+a+t) ω)) =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal (M p)))
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    price μ M f =ᵐ[μ] price μ K (price μ L f) := by
  refine equal_price (price_meas hM hf) (price_meas hK (price_meas hL hf))
    fun u hu => ?_
  obtain ⟨W,hW,he⟩ := prior_block_weight (Z := Z) (s := s) hg q b ha hq hu
  have hw := priced hm hs hZ hl hg r c hr ht hL (s+a) hp' hf hW
  have hrw (ρ : Measure Ω) (v : Ω → ℝ≥0∞) :
      (∫⁻ ω, W (prior Z (s+a) ω) * v ω ∂ρ) =
        ∫⁻ ω in block Z g q b s, u (Z s ω) * v ω ∂ρ := by
    rw [← lintegral_indicator (block_meas hZ hg q b s)]
    exact lintegral_congr fun ω => by rw [he,indicator_mul_left]
  rw [hrw _ (fun ω => f (Z (s+a+t) ω)),
    hrw _ (fun ω => price μ L f (Z (s+a) ω)),
    Measure.restrict_restrict (block_meas hZ hg q b s)] at hw
  rw [price_pair (hZ s) (hZ (s+a+t)) hM hp'' hu hf,
    price_pair (hZ s) (hZ (s+a)) hK hp hu (price_meas hL hf)] at hw
  exact hw

#print axioms compose_price

end
end KiwiLean.P4a.Moving
