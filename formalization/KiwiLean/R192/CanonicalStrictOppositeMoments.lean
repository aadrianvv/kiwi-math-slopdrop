import KiwiLean.R192.StrictStableMixedBound
import KiwiLean.R192.StrictOppositeMoments

/-! # R192 strict Eq. (6) for the actual canonical stable matrix law

The strict mixed bound from the actual pooled witnesses applies on
the positive-measure rectangle of unequal parameters. The two
marginals of the canonical pair are the same and independent, so
the previously checked strict Mellin theorem applies directly.
-/

set_option autoImplicit false

namespace KiwiLean.R192.CanonicalStrictOppositeMoments

open MeasureTheory ProbabilityTheory Matrix
open R192.ResolventMonotonicity R192.StableAnchorWitness R192.StrictGeometricPair
open R192.CanonicalStableMixedBound R192.StrictStableMixedBound R192.StrictOppositeMoments
open R192.MixedBoundFromAnchors R192.OppositeMomentKernel
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal BigOperators

noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A]
    [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A] {n : ℕ}

theorem canonical_opposite_moment_strict (ν : Measure A) [IsFiniteMeasure ν] {α β : ℝ}
    (bpos : 0 < β) (blt : β < α) (hα₁ : α < 1) (dir : A → Fin n → ℝ)
    (dc : ∀ i, Continuous (fun u => dir u i)) (bounded : ∀ u i, |dir u i| ≤ 1)
    (span : Submodule.span ℝ (dir '' ν.support) = ⊤)
    (nonzero : ∀ u, dir u ≠ 0) (noCover : ¬ CoveredByLines (dir '' ν.support) n)
    (i j : Fin n) (distinct : i ≠ j) :
    let μ := canonicalPairLaw ν α dir
    ENNReal.ofReal ((Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))))^n) <
      (∫⁻ w, ENNReal.ofReal ((firstMatrix w).det ^ β) ∂μ) *
      (∫⁻ w, ENNReal.ofReal ((firstMatrix w).det ^ (-β)) ∂μ) := by
  intro μ
  have hα := bpos.trans blt
  let marginal := canonicalLaw ν α dir
  let _ : IsProbabilityMeasure marginal :=
    canonicalLaw_probability ν α dir (fun k => (dc k).measurable)
  let _ : IsProbabilityMeasure μ := by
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
  refine opposite_moment_strict measurable_firstMatrix measurable_secondMatrix
    (firstMatrix_posDef ν hα hα₁ dir dc bounded span) (secondMatrix_posDef ν hα hα₁ dir dc bounded span)
    indep same bpos blt hα₁.le (canonical_mixedBound3 ν hα hα₁ dir dc bounded span)
    i j distinct ?_
  intro radii positive unequal
  simpa only [splitMass, splitProbability, anchorMixed, rosterMixed_univ] using
    strict_canonical_mixed ν hα hα₁ dir dc bounded span nonzero noCover Finset.univ
      radii (fun l _ => positive l) (Finset.mem_univ i) (Finset.mem_univ j) unequal

end
end KiwiLean.R192.CanonicalStrictOppositeMoments
