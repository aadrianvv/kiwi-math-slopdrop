import KiwiLean.R192.StableAnchorWitness
import KiwiLean.R192.OppositeMomentTonelli

/-! # R192 equations (3) and (6) for the genuine canonical stable matrix law -/
namespace KiwiLean.R192.CanonicalStableMixedBound
open MeasureTheory ProbabilityTheory
open R192.ResolventMonotonicity R192.MixedBoundFromAnchors R192.AnchorCloudReplacement
open R192.OppositeMomentTonelli R192.StableAnchorWitness
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A]
  [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A] {n : ℕ}

def paddedBandEquiv : ℕ ≃ ℤ × ℕ :=
  Nat.pairEquiv.symm.trans (Equiv.intEquivNat.symm.prodCongr (Equiv.refl ℕ))

theorem firstMatrix_posDef (ν : Measure A) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    ∀ᵐ w ∂canonicalPairLaw ν α dir, (firstMatrix w).PosDef := by
  let μ := canonicalLaw ν α dir
  have _ : IsProbabilityMeasure μ := canonicalLaw_probability ν α dir (fun i => (dc i).measurable)
  have hf : MeasurePreserving (Prod.fst : Entries n × Entries n → Entries n) (μ.prod μ) μ :=
    measurePreserving_fst
  exact hf.quasiMeasurePreserving.ae (canonicalLaw_positive ν hα hα₁ dir dc bounded span)

theorem secondMatrix_posDef (ν : Measure A) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    ∀ᵐ w ∂canonicalPairLaw ν α dir, (secondMatrix w).PosDef := by
  let μ := canonicalLaw ν α dir
  have _ : IsProbabilityMeasure μ := canonicalLaw_probability ν α dir (fun i => (dc i).measurable)
  have hs : MeasurePreserving (Prod.snd : Entries n × Entries n → Entries n) (μ.prod μ) μ :=
    measurePreserving_snd
  exact hs.quasiMeasurePreserving.ae (canonicalLaw_positive ν hα hα₁ dir dc bounded span)

theorem canonical_mixedBound3 (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    MixedBound3 α firstMatrix secondMatrix (canonicalPairLaw ν α dir) := by
  have _ : IsProbabilityMeasure (canonicalLaw ν α dir) :=
    canonicalLaw_probability ν α dir (fun i => (dc i).measurable)
  have _ : IsProbabilityMeasure (canonicalPairLaw ν α dir) := by
    unfold canonicalPairLaw
    infer_instance
  have hstep := anchorReplacement_of_clouds paddedBandEquiv measurable_firstMatrix
    measurable_secondMatrix (fun r hr => anchorCloudWitness ν hα hα₁ hr dir dc bounded span)
  exact expected_full_lower_bound hstep
    (firstMatrix_posDef ν hα hα₁ dir dc bounded span)
    (secondMatrix_posDef ν hα hα₁ dir dc bounded span)

theorem canonical_opposite_moment_bound (ν : Measure A) [IsFiniteMeasure ν] {α β : ℝ}
    (bpos : 0 < β) (blt : β < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤) :
    let μ := canonicalPairLaw ν α dir
    ENNReal.ofReal ((Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))))^n) ≤
      (∫⁻ w, ENNReal.ofReal ((firstMatrix w).det ^ β) ∂μ) *
      (∫⁻ w, ENNReal.ofReal ((firstMatrix w).det ^ (-β)) ∂μ) := by
  intro μ
  have hα := bpos.trans blt
  let marginal := canonicalLaw ν α dir
  have _ : IsProbabilityMeasure marginal := canonicalLaw_probability ν α dir (fun i => (dc i).measurable)
  have _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (marginal.prod marginal)
    infer_instance
  have h₀ : Measurable (fun x : Entries n => Matrix.of x) := Matrix.measurable_of _ _ _
  have indep : IndepFun (firstMatrix (n := n)) secondMatrix μ :=
    indepFun_prod (X := fun x : Entries n => Matrix.of x) (Y := fun x : Entries n => Matrix.of x) h₀ h₀
  have hf : MeasurePreserving (Prod.fst : Entries n × Entries n → Entries n) (marginal.prod marginal) marginal :=
    measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : Entries n × Entries n → Entries n) (marginal.prod marginal) marginal :=
    measurePreserving_snd
  have same : IdentDistrib (firstMatrix (n := n)) secondMatrix μ μ := by
    refine ⟨measurable_firstMatrix.aemeasurable, measurable_secondMatrix.aemeasurable, ?_⟩
    change Measure.map ((fun x : Entries n => Matrix.of x) ∘ Prod.fst) (marginal.prod marginal) =
      Measure.map ((fun x : Entries n => Matrix.of x) ∘ Prod.snd) (marginal.prod marginal)
    rw [← Measure.map_map h₀ hf.measurable, ← Measure.map_map h₀ hs.measurable, hf.map_eq, hs.map_eq]
  exact opposite_moment_bound measurable_firstMatrix measurable_secondMatrix
    (firstMatrix_posDef ν hα hα₁ dir dc bounded span)
    (secondMatrix_posDef ν hα hα₁ dir dc bounded span)
    indep same bpos blt hα₁.le (canonical_mixedBound3 ν hα hα₁ dir dc bounded span)

end
end KiwiLean.R192.CanonicalStableMixedBound
