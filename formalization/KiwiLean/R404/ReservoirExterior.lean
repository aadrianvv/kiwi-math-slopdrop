import KiwiLean.R404.ReservoirRecords

/-! Exterior-only recording preserves the original product law of hidden
blocks. The geometric assertion needed in FISHER §4 is that the
outermost-circuit record really is exterior-only in this sense. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory

namespace KiwiLean.R404

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Transport actual conditioning along a measure-preserving map.
The event in the source is exactly a measurable preimage, not an
extra condition involving the concealed coordinates. -/
theorem measurePreserving_cond_preimage {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) {T : Set Ξ} (hT : MeasurableSet T) :
    MeasurePreserving f μ[|f ⁻¹' T] ν[|T] := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, cond_apply (hT.preimage hf.measurable), cond_apply hT,
    ← hf.map_eq, Measure.map_apply hf.measurable hT, Measure.map_apply hf.measurable (hT.inter hs)]
  rfl

/-- On a product of an exterior and an unseen probability space,
conditioning on the exterior preserves the complete unseen law. -/
theorem cond_prod_exterior {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν] (T : Set A) :
    (μ.prod ν)[|T ×ˢ (univ : Set B)] = μ[|T].prod ν := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod, measure_univ, mul_one, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.prod_smul_left]

/-- Pull a family of independent functions back along a measure-preserving
map, using the exact product description of their joint law. -/
theorem iIndepFun_pullback {ι : Type*} [Fintype ι]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    {G : ι → Ξ → ℕ} (hG : ∀ i, Measurable (G i)) (hi : iIndepFun G ν) :
    iIndepFun (fun i x => G i (f x)) μ := by
  have hm : Measurable (fun x i => G i x) := Measurable.of_eval hG
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hG i).comp hf.measurable).aemeasurable)).mpr
  change Measure.map ((fun x i => G i x) ∘ f) μ =
    Measure.pi (fun i => Measure.map ((G i) ∘ f) μ)
  rw [← Measure.map_map hm hf.measurable, hf.map_eq,
    hi.map_fun_eq_pi_map (fun i => (hG i).aemeasurable)]
  congr 1
  funext i
  rw [← Measure.map_map (hG i) hf.measurable, hf.map_eq]

section Exterior

variable {A : Type*} [MeasurableSpace A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, MeasurableSpace (B i)]
    {ν : (i : ι) → Measure (B i)} [∀ i, IsProbabilityMeasure (ν i)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {μout : Measure A} [IsFiniteMeasure μout]
    {Φ : Ω → A × ((i : ι) → B i)} (hΦ : MeasurePreserving Φ μ (μout.prod (Measure.pi ν)))
    {T : Set A} (hT : MeasurableSet T) (hpos : μout T ≠ 0)

include hΦ hT hpos

omit [IsFiniteMeasure μ] in
/-- Expose a measurable event in the exterior coordinate after a
measure-preserving dissection into disjoint blocks. The actual
conditional law of all the hidden blocks is exactly their original
product law, not just a collection of uncorrelated marginals. -/
theorem hidden_product_law :
    MeasurePreserving (fun ω => (Φ ω).2) μ[|Φ ⁻¹' (T ×ˢ univ)] (Measure.pi ν) := by
  have h := measurePreserving_cond_preimage hΦ (hT.prod MeasurableSet.univ)
  rw [cond_prod_exterior] at h
  have : IsProbabilityMeasure μout[|T] := cond_isProbabilityMeasure hpos
  exact MeasurePreserving.comp (measurePreserving_snd (μ := μout[|T]) (ν := Measure.pi ν)) h

/-- Under an exterior-only record, the counts in disjoint hidden blocks
are genuinely conditionally independent. -/
theorem hidden_iIndepFun {X : (i : ι) → B i → ℕ} (hX : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω => X i ((Φ ω).2 i)) μ[|Φ ⁻¹' (T ×ˢ univ)] := by
  have hm : μ (Φ ⁻¹' (T ×ˢ univ)) ≠ 0 := by
    rw [← Measure.map_apply hΦ.measurable (hT.prod MeasurableSet.univ),
      hΦ.map_eq, Measure.prod_prod, measure_univ, mul_one]
    exact hpos
  have : IsProbabilityMeasure μ[|Φ ⁻¹' (T ×ˢ univ)] := cond_isProbabilityMeasure hm
  exact iIndepFun_pullback (hidden_product_law hΦ hT hpos)
    (fun i => (hX i).comp (measurable_pi_apply i))
    (iIndepFun_pi (fun i => (hX i).aemeasurable))

omit [IsFiniteMeasure μ] in
/-- The moment generating phase of each count under the record is exactly
the phase under its original block law. -/
theorem hidden_conditional_phase {X : (i : ι) → B i → ℕ} (hX : ∀ i, Measurable (X i))
    (i : ι) (θ : ℝ) :
    (∫ ω, latticePhase θ (X i ((Φ ω).2 i)) ∂μ[|Φ ⁻¹' (T ×ˢ univ)]) =
      ∫ x, latticePhase θ (X i x) ∂ν i := by
  have h := MeasurePreserving.comp (measurePreserving_eval ν i) (hidden_product_law hΦ hT hpos)
  rw [← h.map_eq]
  exact (integral_map (μ := μ[|Φ ⁻¹' (T ×ˢ univ)]) h.measurable.aemeasurable
    (f := fun x => latticePhase θ (X i x))
    (((measurable_of_countable (latticePhase θ)).comp (hX i)).aestronglyMeasurable)).symm

end Exterior

#print axioms hidden_product_law
#print axioms hidden_iIndepFun
#print axioms hidden_conditional_phase

end KiwiLean.R404
