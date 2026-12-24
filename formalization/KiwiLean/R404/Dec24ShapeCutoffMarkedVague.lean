import KiwiLean.R404.Dec24ShapeMarkedMomentLimit
import KiwiLean.R404.Dec24ShapeMassDivision

/-! Removing the extra power of the mass in a compact subinterval of
the positive half-line. The test can be signed; the underlying spatial
weight is the literal product of evaluations of the empirical measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

theorem goodCutoff_marked_mass_vague_tests {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (f : ℝ →ᵇ ℝ) {δ : ℝ} (d : 0<δ) (cut : ∀v≤δ,f v=0) :
    ∃ ℓ : ℝ, ∀ j, Tendsto (fun R : ℝ => R^armExponent *
      ∫ ω in euclideanNoArm R K, shapeTestProd φ (exactShapeEmpirical R ω) *
        f (scaledClusterVolume R ω) ∂siteLaw ((P j).p R)) atTop (𝓝 ℓ) := by
  obtain ⟨_,_,ν,_,weak⟩ := goodCutoff_marked_mass_weak P good φ
  refine ⟨_,fun j => (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (weak j)
    (shapeDivideTest f δ d)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  rw [integral_cutoffMarkedFinite φ ((P j).p R) rp K _ (shapeDivideTest f δ d).continuous.measurable]
  congr 1; apply integral_congr_ae; apply Eventually.of_forall; intro ω
  change (shapeTestProd φ (exactShapeEmpirical R ω)*scaledClusterVolume R ω)*shapeDivideTest f δ d (scaledClusterVolume R ω) = shapeTestProd φ (exactShapeEmpirical R ω)*f (scaledClusterVolume R ω)
  rw [mul_assoc,shapeDivideTest_cancel f d cut]

#print axioms goodCutoff_marked_mass_vague_tests
end KiwiLean.R404.Triangular
end
