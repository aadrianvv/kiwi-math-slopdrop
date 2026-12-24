import KiwiLean.R404.Dec24ShapeActualMomentRatio
import KiwiLean.R404.Dec24ShapeExactSequence

/-! K1613, §3: the abstract compactness/determination theorem applied to
literal moving lattice samples. The inputs are the actual marked-atom
ratios and actual uniform radius tail, not an already conditioned weak
law. The limit has deterministic mass v and compact support almost surely. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shapeExact_common_limit {lam v : ℝ} (hv : 0<v) [Nonempty (ShapeExactSequence lam v)]
    {C : ℝ≥0} {u : ℕ→ℝ≥0} (hu : Tendsto u atTop (𝓝 0))
    (tail : ∀ s : ShapeExactSequence lam v, ∀ᶠ i in atTop, ∀ k, s.law i (shapeCompact C k)ᶜ≤u k)
    (ratios : ∀ (m : ℕ) (a : Fin m→ShapeCompactTest), ∃ L : ℝ, ∀ s : ShapeExactSequence lam v,
       Tendsto (fun i => markedAtom (fun j => (a j).val) (s.p i) (s.R i) (s.n i) /
          fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 L)) :
    ∃ Q : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)),
      (∀ s : ShapeExactSequence lam v, Tendsto s.law atTop (𝓝 Q)) ∧
      (∀ᵐ μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass=Real.toNNReal v ∧ ∃ k, μ∈shapeCompact C k) := by
  have cap (s : ShapeExactSequence lam v) : ∀ᶠ i in atTop, ∀ᵐ μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C :=
    (tail s).mono fun i hi => (outerCompact_ae_compact_support hu hi).mono fun μ h => by
      obtain ⟨k,hk⟩ := h
      exact hk.1
  have tests (m : ℕ) (a : Fin m→ShapeCompactTest) : ∃ L : ℝ, ∀ s : ShapeExactSequence lam v,
      Tendsto (fun i => ∫ μ, shapeMixedTest a μ ∂(s.law i:Measure (FiniteMeasure (ℝ×ℝ)))) atTop (𝓝 L) := by
    obtain ⟨L,hL⟩ := ratios m a
    refine ⟨L,fun s => ?_⟩
    exact (hL s).congr' (Eventually.of_forall fun i => (exactShapeWeakLaw_mixed_ratio a (s.p i) (s.n i) (s.R i) (s.positive i)).symm)
  obtain ⟨Q,hQ,hlim⟩ := common_shapeLaw_limit_of_mixed_tests (fun s : ShapeExactSequence lam v => s.law) hu tail cap tests
  let s := Classical.arbitrary (ShapeExactSequence lam v)
  have cluster : ClusterPt Q (Filter.map s.law atTop) := ClusterPt.of_le_nhds (hlim s)
  exact ⟨Q,hlim,(shapeLaw_cluster_mass cluster (s.mass_tendsto hv.le) s.ae_mass).and
    (outerCompact_ae_compact_support hu hQ)⟩

#print axioms shapeExact_common_limit
end KiwiLean.R404.Triangular
end
