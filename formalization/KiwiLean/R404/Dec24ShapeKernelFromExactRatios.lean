import KiwiLean.R404.Dec24ShapeActualJointContinuity
import KiwiLean.R404.Dec24ShapeActualCommonLimit

/-! K1613, §3: the literal exact-size shape kernel, jointly weakly
continuous on all real tilts and strictly positive target masses.
The two inputs are actual local marked-atom ratios and the explicit
radius tail in compact windows; no weak limit is assumed. The kernel
has total mass v and compact support almost surely. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeKernel_from_exact_ratios_and_tails (llt : Shape.ScalarLLT)
    (tails : ∀ t : ShapeParameter, ∃ (C : ℝ≥0) (u : ℕ→ℝ≥0), Tendsto u atTop (𝓝 0) ∧
      ∀ s : ShapeExactSequence t.1 t.2.val, ∀ᶠ i in atTop, ∀ k, s.law i (shapeCompact C k)ᶜ≤u k)
    (ratios : ∀ t : ShapeParameter, ∀ (m : ℕ) (a : Fin m→ShapeCompactTest), ∃ L : ℝ,
      ∀ s : ShapeExactSequence t.1 t.2.val,
        Tendsto (fun i => markedAtom (fun j => (a j).val) (s.p i) (s.R i) (s.n i) /
          fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 L)) :
    ∃ Q : ShapeParameter→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)),
      Continuous Q ∧ (∀ t, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))) ∧
      ∀ t, ∀ᵐ μ ∂(Q t:Measure (FiniteMeasure (ℝ×ℝ))),
        μ.mass=Real.toNNReal t.2.val ∧ ∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0 := by
  have exist (t : ShapeParameter) : ∃ q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)),
      (∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 q)) ∧
      ∀ᵐ μ ∂(q:Measure (FiniteMeasure (ℝ×ℝ))),
        μ.mass=Real.toNNReal t.2.val ∧ ∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0 := by
    obtain ⟨C,u,hu,tail⟩ := tails t
    let : Nonempty (ShapeExactSequence t.1 t.2.val) := exists_shapeExactSequence llt t.1 t.2.val t.2.property
    obtain ⟨q,hq,hgood⟩ := shapeExact_common_limit t.2.property hu tail (ratios t)
    refine ⟨q,hq,hgood.mono ?_⟩
    rintro μ ⟨hm,k,hk⟩
    exact ⟨hm,k,hk.2⟩
  choose Q Qlim Qgood using exist
  exact ⟨Q,continuous_exactShapeKernel llt Q Qlim,Qlim,Qgood⟩

#print axioms shapeKernel_from_exact_ratios_and_tails
end KiwiLean.R404.Triangular
end
