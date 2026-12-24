import KiwiLean.R404.Dec24ShapeScalarFromPrinted
import KiwiLean.R404.Dec24ShapeMarkedFromPrinted
import KiwiLean.R404.Dec24ShapeDiagonalFromPrinted
import KiwiLean.R404.Dec24ShapeKernelFromCompactTail
import KiwiLean.R404.Dec24ShapeDiagonalCutoffAdapter
/-! K1613, Theorem A assembled from the original printed percolation
inputs, with actual jointly continuous exact-size shape laws, compact
support, total mass v, and nonatomicity. No separate abstract limiting
marked law, conditional density, scalar LLT, or compactness premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem exact_shape_kernel_from_printed
    {ε ρ G B b c d C η A β : ℝ} {D : ℝ → Set Site} {free : Bool}
    (ep : 0<ε) (eh : ε<1/2)
    (family : ∀ e : ℝ, 0<e → e<1/2 → ∃ q g γ : ℝ, PublishedStrips e q g γ)
    (upper : PublishedUpperProduct ε ρ G free) (hG : 0<G)
    (decay : PublishedMinorityRectangle ε B b) (hB : 0<B) (hb : 0<b) (hρ : 0<ρ)
    (oneWord : PublishedOneWord) (hc : 0<c) (hd : 0<d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : Sharp (fun R => annularWeight (D R)) c)
    (hη : 0<η) (disk : KiwiLean.R398.Arm.DiskPrefactor d η)
    (mixed : FixedCircleFourUpper D C) (nolin4 : PrintedNolinFour ε)
    {h:Z≃ₜBound} (path:Published98 h (fun n => Clock.weight (Clock.diskExit n)) T)
    (words : PublishedSixWordsAtOrigin ε free) (hA : 0≤A) (hβ : 0<β)
    (unit : ∀ a : ℝ, 0<a → a<1 → ∀ᶠ R : ℝ in atTop,
      (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ A*a^(2+β)) :
    ∃ Q : ShapeParameter→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)),
      Continuous Q ∧ (∀ t, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))) ∧
      ∀ t, ∀ᵐ μ : FiniteMeasure (ℝ×ℝ) ∂(Q t:Measure (FiniteMeasure (ℝ×ℝ))),
        μ.mass=Real.toNNReal t.2.val ∧ (∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0) ∧
        ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 :=by
  have llt := scalar_llt_from_printed ep eh family upper hG decay hB hb hρ oneWord hc hd
    circles sharp4 hη disk mixed nolin4 path words hA hβ unit
  apply shapeKernel_from_compact_tail_and_marked_atoms llt
  · intro t
    have vp : 0<t.2.val := t.2.property
    exact conditional_radius_on_compacts_from_printed (by positivity : 0 < |t.1| + 1)
      (by positivity : 0 < t.2.val / 2) (by linarith : 0 < t.2.val + 1)
      ep eh family upper hG decay hB hb hρ oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit
  · intro t m a
    exact marked_exact_ratios_from_printed t.2.property ep eh family upper hG decay hB hb hρ
      oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit
      (fun i => (a i).val) (fun i => (a i).property)
  · intro t k
    exact diagonal_tests_from_cutoff_estimates k
      (diagonal_reference_from_printed t.2.property ep eh family upper hG decay hB hb hρ
        oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit k)

#print axioms exact_shape_kernel_from_printed
end KiwiLean.R404.Triangular.Shape
end
