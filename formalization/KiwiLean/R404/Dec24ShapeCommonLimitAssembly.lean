import KiwiLean.R404.Dec24ShapeLawDetermination

/-! K1613, §3: an actual tight family of spatial laws with deterministic
bounded mass and common limits for every finite product of compact
nonnegative tests has a unique common weak limit. No mass-conditioned
law or joint-continuity result is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapeMixedTest {m : ℕ} (a : Fin m→ShapeCompactTest) (μ : FiniteMeasure (ℝ×ℝ)) : ℝ :=
  ∏ i, shapeEval (a i) μ

theorem continuous_shapeMixedTest {m : ℕ} (a : Fin m→ShapeCompactTest) : Continuous (shapeMixedTest a) := by
  unfold shapeMixedTest
  exact continuous_finsetProd _ (fun i _ => (shapeEval (a i)).continuous)

theorem shapeMixedTest_nonneg {m : ℕ} (a : Fin m→ShapeCompactTest) (μ : FiniteMeasure (ℝ×ℝ)) :
    0≤shapeMixedTest a μ := Finset.prod_nonneg (fun _ _ => shapeEval_nonneg _ _)

theorem shapeMixedTest_bound {m : ℕ} (a : Fin m→ShapeCompactTest) (C : ℝ≥0) :
    ∃ B≥0, ∀ μ : FiniteMeasure (ℝ×ℝ), μ.mass≤C → shapeMixedTest a μ≤B := by
  choose M hM hm using fun i : Fin m => shapeEval_bound_on_mass (a i) C
  refine ⟨∏ i, M i,Finset.prod_nonneg (fun i _ => hM i),?_⟩
  intro μ hμ
  exact Finset.prod_le_prod₀ (fun i _ => shapeEval_nonneg _ _) (fun i _ =>
    (le_abs_self _).trans (hm i μ hμ))

private def boundedMixedTest {m : ℕ} (a : Fin m→ShapeCompactTest) (B : ℝ) (hB : 0≤B) :
    BoundedContinuousFunction (FiniteMeasure (ℝ×ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun μ => min B (shapeMixedTest a μ))
    (continuous_const.min (continuous_shapeMixedTest a)) B
    (fun μ => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min hB (shapeMixedTest_nonneg a μ))]; exact min_le_left _ _)

theorem shapeLaw_cluster_mixedTest {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (hν : ClusterPt ν (Filter.map P atTop))
    {C : ℝ≥0} (capP : ∀ᶠ n in atTop, ∀ᵐ μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (capν : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    {m : ℕ} (a : Fin m→ShapeCompactTest) {L : ℝ}
    (h : Tendsto (fun n => ∫ μ, shapeMixedTest a μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop (𝓝 L)) :
    (∫ μ, shapeMixedTest a μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))))=L := by
  obtain ⟨B,hB,bd⟩ := shapeMixedTest_bound a C
  let f := boundedMixedTest a B hB
  have eq (μ : FiniteMeasure (ℝ×ℝ)) (hμ : μ.mass≤C) : f μ=shapeMixedTest a μ :=
    min_eq_right (bd μ hμ)
  have t : Tendsto (fun n => ∫ μ, f μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop (𝓝 L) :=
    h.congr' (capP.mono fun n hn => (integral_congr_ae (hn.mono eq)).symm)
  have H := shapeLaw_cluster_test_limit hν f t
  rw [←integral_congr_ae (capν.mono eq)]
  exact H

theorem common_shapeLaw_limit_of_mixed_tests {σ : Type*} [Nonempty σ]
    (P : σ→ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) {C : ℝ≥0} {u : ℕ→ℝ≥0}
    (hu : Tendsto u atTop (𝓝 0))
    (tail : ∀ j, ∀ᶠ n in atTop, ∀ k, P j n (shapeCompact C k)ᶜ≤u k)
    (cap : ∀ j, ∀ᶠ n in atTop, ∀ᵐ μ ∂(P j n:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C)
    (tests : ∀ (m : ℕ) (a : Fin m→ShapeCompactTest), ∃ L : ℝ, ∀ j,
      Tendsto (fun n => ∫ μ, shapeMixedTest a μ ∂(P j n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop (𝓝 L)) :
    ∃ ν∈shapeOuterCompact C u, ∀ j, Tendsto (P j) atTop (𝓝 ν) := by
  let j₀ := Classical.arbitrary σ
  obtain ⟨ν,hν,hcluster⟩ := shapeLaw_clusterPt hu (tail j₀)
  have capν : ∀ᵐ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C :=
    (outerCompact_ae_compact_support hu hν).mono fun μ h => by obtain ⟨k,hk⟩ := h; exact hk.1
  refine ⟨ν,hν,?_⟩
  intro j
  apply shapeLaw_tendsto_of_unique_clusterPt hu (tail j)
  intro Q hQ hc
  have capQ : ∀ᵐ μ ∂(Q:Measure (FiniteMeasure (ℝ×ℝ))), μ.mass≤C :=
    (outerCompact_ae_compact_support hu hQ).mono fun μ h => by obtain ⟨k,hk⟩ := h; exact hk.1
  apply shapeOuterLaws_determined_by_products hu hQ hν
  intro m a
  obtain ⟨L,hL⟩ := tests m a
  exact (shapeLaw_cluster_mixedTest hc (cap j) capQ a (hL j)).trans
    (shapeLaw_cluster_mixedTest hcluster (cap j₀) capν a (hL j₀)).symm

#print axioms common_shapeLaw_limit_of_mixed_tests
end KiwiLean.R404.Triangular
end
