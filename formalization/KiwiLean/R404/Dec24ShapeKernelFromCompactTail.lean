import KiwiLean.R404.Dec24ShapeKernelNonatomic
import KiwiLean.R404.Dec24ShapeSequenceEnvelope

/-! K1613, §3: use the actual compact-window conditional radius theorem
of §4 to supply the common nested Prokhorov envelope for every moving
mesh sequence. Only the true marked exact-atom limits and near-diagonal
estimates remain as inputs here. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeKernel_from_compact_tail_and_marked_atoms (llt : Shape.ScalarLLT)
    (tail : ∀ t : ShapeParameter, Shape.CompactRadiusTail (|t.1| + 1) (t.2.val/2) (t.2.val+1))
    (ratios : ∀ t : ShapeParameter, ∀ (m : ℕ) (a : Fin m→ShapeCompactTest), ∃ L : ℝ,
      ∀ s : ShapeExactSequence t.1 t.2.val,
        Tendsto (fun i => markedAtom (fun j => (a j).val) (s.p i) (s.R i) (s.n i) /
          fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 L))
    (diagonal : ∀ (t : ShapeParameter) (k : ℕ), ∃ h : ℕ→BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ,
      (∀ j z, 0≤h j z) ∧ (∀ j z, z∈shapeDiagonal k → 1≤h j z) ∧
      ∀ j, ∃ s : ShapeExactSequence t.1 t.2.val, ∀ᶠ i in atTop,
        (∫ μ, Shape.pairEval (h j) μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))))≤1/((j:ℝ)+1)) :
    ∃ Q : ShapeParameter→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)),
      Continuous Q ∧ (∀ t, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))) ∧
      ∀ t, ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q t:Measure (FiniteMeasure (ℝ×ℝ))),
        μ.mass=Real.toNNReal t.2.val ∧ (∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0) ∧
        ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 := by
  apply shapeKernel_nonatomic_from_exact_tests llt _ ratios diagonal
  intro t
  obtain ⟨A,_hA,hcon,hend⟩ := Shape.uniform_sequence_shape_tightness t.2.property (tail t)
  exact ⟨Real.toNNReal (t.2.val+1),Shape.compactEnvelope A (Shape.shapeRate/2),hcon,hend⟩

#print axioms shapeKernel_from_compact_tail_and_marked_atoms
end KiwiLean.R404.Triangular
end
