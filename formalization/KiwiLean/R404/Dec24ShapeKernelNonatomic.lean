import KiwiLean.R404.Dec24ShapeKernelFromExactRatios
import KiwiLean.R404.Dec24ShapePairEvalTransfer
import KiwiLean.R404.Dec24ShapeDiagonalNull

/-! K1613, §3: the complete abstract assembly of Theorem A from actual
marked exact-atom ratios, compact-window radius tails and genuine
near-diagonal two-point exact-size upper estimates. Convergence of
joint tests is deduced from the weak law; no nonatomicity assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeKernel_nonatomic_from_exact_tests (llt : Shape.ScalarLLT)
    (tails : ∀ t : ShapeParameter, ∃ (C : ℝ≥0) (u : ℕ→ℝ≥0), Tendsto u atTop (𝓝 0) ∧
      ∀ s : ShapeExactSequence t.1 t.2.val, ∀ᶠ i in atTop, ∀ k, s.law i (shapeCompact C k)ᶜ≤u k)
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
  obtain ⟨Q,cQ,Qlim,Qgood⟩ := shapeKernel_from_exact_ratios_and_tails llt tails ratios
  refine ⟨Q,cQ,Qlim,?_⟩
  intro t
  let C := Real.toNNReal t.2.val+1
  have hC : Real.toNNReal t.2.val<C := lt_add_of_pos_right _ zero_lt_one
  have capQ : ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q t:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C :=
    (Qgood t).mono fun μ hμ => by rw [hμ.1]; exact hC.le
  have tests (k : ℕ) : ∃ h : ℕ→BoundedContinuousFunction ((ℝ×ℝ)×(ℝ×ℝ)) ℝ,
      (∀ j z, 0≤h j z) ∧ (∀ j z, z∈shapeDiagonal k → 1≤h j z) ∧
      ∀ j, (∫ μ, Shape.pairEval (h j) μ ∂(Q t:Measure (FiniteMeasure (ℝ×ℝ))))≤1/((j:ℝ)+1) := by
    obtain ⟨h,hn,hc,hs⟩ := diagonal t k
    refine ⟨h,hn,hc,?_⟩
    intro j
    obtain ⟨s,hs⟩ := hs j
    have capP : ∀ᶠ i in atTop, ∀ᵐ μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C :=
      ((s.mass_tendsto t.2.property.le).eventually (gt_mem_nhds hC)).mono
        (fun i hi => (s.ae_mass i).mono fun μ hμ => by rw [hμ]; exact hi.le)
    exact shapePairTest_limit_upper (Qlim t s) capP capQ (h j) (hn j) hs
  have ha := shapeLaw_ae_nonatomic_of_diagonal_tests (Q t) capQ tests
  filter_upwards [Qgood t,ha] with μ hg hnon
  exact ⟨hg.1,hg.2,hnon⟩

#print axioms shapeKernel_nonatomic_from_exact_tests
end KiwiLean.R404.Triangular
end
